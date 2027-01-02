//! The functions that are filters: `in()`, `cidr()` and `wildcard()`.
//!
//! What is proved: the predicate of such a call holds of a row where `meaning`'s
//! `in_said`, `cidr_said` and `wildcard_said` say that the call holds. A call that
//! they say nothing of is left out: it is the vendor's.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{arg_written, misfits};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network, lemma_compared_ones, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, fold, glob as matched, pieces, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, From, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, says};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{self, put};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{against, asking, beside, decided, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::As;
#[cfg(verus_keep_ghost)]
use crate::words::Elements;
use crate::words::{Case, Truth, Wildcards};

use super::compared::text_test;
#[cfg(verus_keep_ghost)]
use super::compared::{as_texts, lemma_any_passes};
use super::filter::trimmed;
#[cfg(verus_keep_ghost)]
use super::filter::{lemma_event_values, lemma_trimmed};
#[cfg(verus_keep_ghost)]
use super::given::lemma_argument;
use super::given::{Named, field_in, named};
#[cfg(verus_keep_ghost)]
use super::meaning::event_value;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, args_of, argument, cidr_said, field, field_named, field_of, ignoring, in_said,
    items_of, literal, literal_of, literals, open_name, parameter_of, settled, some_matches,
    text_matches, wildcard_said,
};
use super::names::has_char;
#[cfg(verus_keep_ghost)]
use super::patterns::{open_case, two_cases};
#[cfg(verus_keep_ghost)]
use super::seen::{Place, lemma_field_seen, one_string};
use super::steps::{given, items_in};
use super::{Columns, Lowerer, text};

verus! {

/// Whether a predicate says of a row what a reading of the call says, and the reading
/// does say it.
pub(super) open spec fn passes_as(
    of: Place,
    p: Predicate,
    said: spec_fn(Asked) -> Option<bool>,
) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> (said(q) matches Some(b) && true_when(w, p, s, b))
}

/// Whether a call is the vendor's: it has an argument that is none of its function's, or
/// `meaning` says nothing of it for any row of these columns.
pub(super) open spec fn leaves(
    of: Place,
    call: Call,
    name: Text,
    said: spec_fn(Asked) -> Option<bool>,
) -> bool {
    ||| call.stray
    ||| !meaning::binds(name, args_of(call))
    ||| forall|q: Asked| q.cols == of.cols ==> (#[trigger] said(q)) is None
}

/// Whether an argument has no one text: it writes none, or it is a parameter whose text
/// the vendor gives.
pub(super) closed spec fn unwritten(arg: Arg) -> bool {
    !settled(arg) || forall|q: Asked| (#[trigger] literal(q, arg)) is None
}

/// The same of the field that it names.
spec fn unnamed(arg: Arg) -> bool {
    parameter_of(arg) is Some || forall|q: Asked| (#[trigger] field_named(q, arg)) is None
}

/// Whether an argument writes this text whatever the vendor gives a parameter.
pub(super) open spec fn always(arg: Arg, text: Text) -> bool {
    forall|q: Asked| #[trigger] literal(q, arg) == Some(text)
}

/// Whether the tests of a value ask it for texts so: each is the whole of it where
/// there is no star, and a glob of the module where there is one.
pub(super) open spec fn asked_for(op: Op, case: Choice<Case>, starred: bool) -> bool {
    if starred {
        op == Op::Glob(case, Wildcards::Star)
    } else {
        op == Op::Eq(Some(case)) || (op == Op::Eq(None) && case.formal() == Case::Exact.formal())
    }
}

/// The letter case that such a test takes in an environment.
pub(super) open spec fn in_case(case: Choice<Case>, ignore: bool) -> bool {
    if ignore {
        open_case(open_name("ignore_case"@), case)
    } else {
        case.formal() == Case::Exact.formal()
    }
}

/// A text with no star is asked for whole, each letter in its case.
#[verifier::rlimit(60)]
proof fn lemma_whole(t: Text, v: Text, case: Case)
    requires
        !(case is Full),
        !v.contains('*'),
    ensures
        matched(t, meaning::pieces(v, case)) == (t == fold(case, v)),
    decreases v.len(),
{
    let of = meaning::pieces(v, case);
    let whole = fold(case, v);
    if v.len() == 0 {
        assert(whole =~= Seq::empty());
        assert((t == whole) == (t.len() == 0)) by {
            if t.len() == 0 {
                assert(t =~= whole);
            }
        }
    } else {
        let rest = v.skip(1);
        let one = fold(case, seq![v[0]]);
        assert(v.contains(v[0]));
        assert(!rest.contains('*')) by {
            if rest.contains('*') {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == '*';
                assert(v[i + 1] == '*');
            }
        }
        assert(of[0] == Piece::Is(one));
        assert(of.skip(1) =~= meaning::pieces(rest, case));
        assert(one.len() == 1);
        assert(whole =~= one + fold(case, rest));
        lemma_whole(t.skip(1), rest, case);
        if t == whole {
            assert(t.take(1) =~= one);
            assert(t.skip(1) =~= fold(case, rest));
        }
        if starts(t, one) && t.skip(1) == fold(case, rest) {
            assert(t =~= t.take(1) + t.skip(1));
        }
    }
}

/// One value against one text, in a letter case.
proof fn lemma_cased(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    v: Value,
    x: Text,
    of: Text,
)
    requires
        op is Eq || op == means::Op::Glob(means::Choice::Set(Wildcards::Star)),
        op is Eq ==> x == of && !x.contains('*'),
        op is Glob ==> pieces(x, Wildcards::Star, case) == meaning::pieces(of, case),
        !(case is Full),
    ensures
        (compare(e, own, asking(op, case, Some(As::Str)), v, Value::Str(x)) is True)
            == text_matches(v, of, case),
{
    hide(compare);
    hide(fold);
    hide(matched);
    hide(pieces);
    if op is Eq {
        lemma_cased_equal(e, own, case, v, x);
        if let Some(s) = as_text(v) {
            lemma_whole(fold(case, s), x, case);
        }
    } else {
        lemma_cased_found(e, own, op, case, v, x);
        if let Some(s) = as_text(v) {
            reveal(on_texts);
        }
    }
}

/// Two texts are the same where they are the same in the letter case.
proof fn lemma_cased_equal(e: Env, own: Map<Text, Text>, case: Case, v: Value, x: Text)
    ensures
        (compare(e, own, asking(means::Op::Eq, case, Some(As::Str)), v, Value::Str(x)) is True) == (
        as_text(v) matches Some(s) && fold(case, s) == fold(case, x)),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(in_network);
    hide(on_texts);
    hide(fold);
    lemma_one_is_settled(v);
    assert(as_text(Value::Str(x)) == Some(x));
}

/// A glob is asked of the text of the value, where it has one.
proof fn lemma_cased_found(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    v: Value,
    x: Text,
)
    requires
        op is Glob,
    ensures
        (compare(e, own, asking(op, case, Some(As::Str)), v, Value::Str(x)) is True) == (as_text(
            v,
        ) matches Some(s) && on_texts(e, own, op, case, s, x) is True),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::value::key);
    hide(in_network);
    hide(on_texts);
    lemma_one_is_settled(v);
    assert(as_text(Value::Str(x)) == Some(x));
}

/// A test of several values, not negated, passes where the value meets one of them.
proof fn lemma_some_pass(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    how: How,
    v: Value,
    values: Seq<Value>,
)
    requires
        one_string(v),
        forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Str,
        !how.all,
        !how.negated,
        how.every is None,
        how.missing == Truth::False,
    ensures
        passes(e, own, op, case, how, v, values) == exists|i: int|
            0 <= i < values.len() && compare(
                e,
                own,
                asking(op, case, how.converted),
                v,
                #[trigger] values[i],
            ) is True,
{
    hide(compare);
    assert(one(v) == v && listed(one(v)) == seq![v]);
    lemma_compared_ones(values, Elements::Any);
    assert(against(values) =~= values);
    assert(listed(one(v))[0] == v);
    assert forall|i: int| 0 <= i < values.len() implies (decided(
        e,
        own,
        op,
        case,
        how.converted,
        v,
        #[trigger] values[i],
        true,
    ) == (compare(e, own, asking(op, case, how.converted), v, values[i]) is True)) by {}
    assert(beside(e, own, op, case, how.converted, listed(one(v))[0], values, true, false)
        == exists|i: int|
        0 <= i < values.len() && compare(
            e,
            own,
            asking(op, case, how.converted),
            v,
            #[trigger] values[i],
        ) is True);
}

/// The case of such a test in an environment is the one that ignoring asks for.
pub(super) proof fn lemma_case_taken(
    op: Op,
    case: Choice<Case>,
    starred: bool,
    ignore: bool,
    t: means::Test,
    q: Asked,
)
    requires
        asked_for(op, case, starred),
        in_case(case, ignore),
        op_says(op, t.op),
        case_says(op, t.case),
    ensures
        taken(q.env, t.case) == ignoring(q, ignore),
        t.op == if starred {
            means::Op::Glob(means::Choice::Set(Wildcards::Star))
        } else {
            means::Op::Eq
        },
{
    Case::Exact.lemma_reads();
    Wildcards::Star.lemma_reads();
    if ignore {
        let why = choose|why: Unknown|
            why.name() == open_name("ignore_case"@) && #[trigger] two_cases(why) == case.formal();
        lemma_open_option(why, Case::Ascii, Case::Simple, t.case);
    }
}

/// Such a test holds where the value matches one of the patterns.
proof fn lemma_any_text(
    q: Asked,
    w: World,
    s: Scope,
    r: Predicate,
    of: Term,
    op: Op,
    case: Choice<Case>,
    starred: bool,
    ignore: bool,
    terms: Seq<Term>,
    texts: Seq<Text>,
    patterns: Seq<Text>,
    v: Value,
)
    requires
        q.env == w.env,
        asked_for(op, case, starred),
        in_case(case, ignore),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> made_so(p, of, op, terms, as_texts(false, Truth::False)),
        worth(w, of, s, v),
        one_string(v),
        terms.len() == texts.len(),
        terms.len() == patterns.len(),
        forall|i: int|
            0 <= i < terms.len() ==> worth(w, #[trigger] terms[i], s, Value::Str(texts[i])),
        forall|i: int|
            #![trigger texts[i]]
            #![trigger patterns[i]]
            0 <= i < terms.len() ==> says_pattern(texts[i], patterns[i], starred) && (!starred
                ==> !texts[i].contains('*')),
    ensures
        true_when(
            w,
            r,
            s,
            exists|i: int|
                0 <= i < patterns.len() && text_matches(
                    v,
                    #[trigger] patterns[i],
                    ignoring(q, ignore),
                ),
        ),
{
    hide(compare);
    let holds = exists|i: int|
        0 <= i < patterns.len() && text_matches(v, #[trigger] patterns[i], ignoring(q, ignore));
    let how = as_texts(false, Truth::False);
    let values = texts.map_values(|x: Text| Value::Str(x));
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        holds,
    ) by {
        let t = p->Test_0;
        let letters = taken(w.env, t.case);
        lemma_case_taken(op, case, starred, ignore, t, q);
        assert forall|i: int| 0 <= i < terms.len() implies worth(
            w,
            #[trigger] terms[i],
            s,
            values[i],
        ) by {}
        lemma_made_so_tells(w, p, of, op, terms, how, s, v, values);
        lemma_some_pass(w.env, w.module.tokenizers, t.op, letters, how, v, values);
        assert forall|i: int| 0 <= i < patterns.len() implies (compare(
            w.env,
            w.module.tokenizers,
            asking(t.op, letters, Some(As::Str)),
            v,
            #[trigger] values[i],
        ) is True) == text_matches(v, patterns[i], letters) by {
            assert(values[i] == Value::Str(texts[i]));
            lemma_cased(w.env, w.module.tokenizers, t.op, letters, v, texts[i], patterns[i]);
        }
        let met = exists|i: int|
            0 <= i < values.len() && compare(
                w.env,
                w.module.tokenizers,
                asking(t.op, letters, Some(As::Str)),
                v,
                #[trigger] values[i],
            ) is True;
        if holds {
            let i = choose|i: int|
                0 <= i < patterns.len() && text_matches(
                    v,
                    #[trigger] patterns[i],
                    ignoring(q, ignore),
                );
            assert(values[i] == Value::Str(texts[i]));
            assert(met);
        }
        if met {
            let i = choose|i: int|
                0 <= i < values.len() && compare(
                    w.env,
                    w.module.tokenizers,
                    asking(t.op, letters, Some(As::Str)),
                    v,
                    #[trigger] values[i],
                ) is True;
            assert(text_matches(v, patterns[i], letters));
        }
    }
}

/// Whether a text of the module asks what a pattern asks: it is the pattern, or, as a
/// glob, has its pieces in every letter case.
spec fn says_pattern(x: Text, pattern: Text, globs: bool) -> bool {
    if globs {
        forall|case: Case| #[trigger]
            pieces(x, Wildcards::Star, case) == meaning::pieces(pattern, case)
    } else {
        x == pattern
    }
}

/// Whether a term is a text that asks what a pattern asks.
spec fn is_pattern(of: Term, pattern: Text, globs: bool) -> bool {
    exists|x: Text| #[trigger]
        says_pattern(x, pattern, globs) && forall|w: World, s: Scope| #[trigger]
            worth(w, of, s, Value::Str(x))
}

/// The text that such a term is.
spec fn text_of(of: Term, pattern: Text, globs: bool) -> Text {
    choose|x: Text| #[trigger]
        says_pattern(x, pattern, globs) && forall|w: World, s: Scope| #[trigger]
            worth(w, of, s, Value::Str(x))
}

/// An address is compared with a network as `meaning` asks.
proof fn lemma_network(e: Env, own: Map<Text, Text>, case: Case, v: Value, x: Text)
    requires
        one_string(v),
    ensures
        (compare(e, own, asking(means::Op::Cidr, case, None), v, Value::Str(x)) is True) == (
        in_network(v, Value::Str(x)) is True),
{
    hide(in_network);
    assert(one(v) == v);
    assert(v is Missing ==> !(in_network(v, Value::Str(x)) is True)) by {
        reveal(in_network);
    }
}

/// A parameter that is none of those a call may be given is not given.
proof fn lemma_not_given(call: Call, name: Text, names: Seq<&str>)
    requires
        opentide_cql::reading::each_once(call.args@, names),
        forall|k: int| 0 <= k < names.len() ==> (#[trigger] names[k])@ != name,
    ensures
        argument(args_of(call), name) is None,
{
    lemma_argument(call.args@, name);
    lemma_none_named(call.args@, name);
}

/// The arguments of a filter are each of a parameter it has, and none twice: one that is
/// none of some names is of another parameter.
pub(super) proof fn lemma_misfit(call: Call, name: Text, names: Seq<&str>, i: int)
    requires
        meaning::binds(name, args_of(call)),
        misfits(call.args@, names, i),
    ensures
        0 <= i < args_of(call).len(),
        meaning::is_parameter(name, args_of(call)[i].0),
        argument(args_of(call), args_of(call)[i].0) is Some,
        forall|k: int| 0 <= k < names.len() ==> (#[trigger] names[k])@ != args_of(call)[i].0,
{
    let args = args_of(call);
    assert(args[i].0 == call.args@[i].0@);
    lemma_has(args, i);
    assert forall|j: int| 0 <= j < i implies (#[trigger] call.args@[j]).0@ != call.args@[i].0@ by {
        assert(args[j].0 == call.args@[j].0@);
    }
}

/// An argument that a call has is found by its name.
proof fn lemma_has(args: Seq<(Text, Arg)>, i: int)
    requires
        0 <= i < args.len(),
    ensures
        argument(args, args[i].0) is Some,
    decreases args.len(),
{
    if i > 0 && args[0].0 != args[i].0 {
        assert(args.skip(1)[i - 1] == args[i]);
        lemma_has(args.skip(1), i - 1);
    }
}

/// `in()` with an argument twice, or one that is none of its page's, is the vendor's.
proof fn lemma_in_only(call: Call, names: Seq<&str>)
    requires
        names =~= seq!["field", "values", "ignoreCase"],
        exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        !meaning::binds("in"@, args_of(call)),
{
    if meaning::binds("in"@, args_of(call)) {
        lemma_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, "in"@, names, i);
        assert(names[0]@ == "field"@ && names[1]@ == "values"@ && names[2]@ == "ignoreCase"@);
    }
}

/// The same of `wildcard()`.
proof fn lemma_wildcard_only(call: Call, names: Seq<&str>)
    requires
        names =~= seq!["field", "pattern", "ignoreCase", "includeEverythingOnAsterisk"],
        exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        !meaning::binds("wildcard"@, args_of(call)),
{
    if meaning::binds("wildcard"@, args_of(call)) {
        lemma_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, "wildcard"@, names, i);
        assert(names[0]@ == "field"@ && names[1]@ == "pattern"@);
        assert(names[2]@ == "ignoreCase"@ && names[3]@ == "includeEverythingOnAsterisk"@);
    }
}

/// Whether `cidr()` is the vendor's.
#[verifier::opaque]
spec fn cidr_left(call: Call) -> bool {
    ||| call.stray
    ||| !meaning::binds("cidr"@, args_of(call))
    ||| forall|q: Asked| (#[trigger] cidr_said(q, args_of(call))) is None
}

/// It is with an argument twice, and with a list from a file, which no definition here
/// says.
proof fn lemma_cidr_only(call: Call, names: Seq<&str>)
    requires
        names =~= seq!["field", "subnet", "negate"],
        exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        cidr_left(call),
{
    reveal(cidr_left);
    if meaning::binds("cidr"@, args_of(call)) {
        lemma_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, "cidr"@, names, i);
        assert(names[0]@ == "field"@ && names[1]@ == "subnet"@ && names[2]@ == "negate"@);
    }
}

/// It is where one of its arguments is not what its page asks for.
proof fn lemma_cidr_left(call: Call)
    requires
        ({
            let args = args_of(call);
            ||| flag_unsaid(call, "negate"@, false)
            ||| forall|q: Asked| #[trigger] meaning::flag(q, args, "negate"@, false) == Some(true)
            ||| forall|q: Asked| (#[trigger] field_of(q, args, "field"@)) is None
            ||| !meaning::plain_field(args)
            ||| argument(args, "subnet"@) is None
            ||| argument(args, "subnet"@) matches Some(list) && items_of(list).len() == 0
            ||| argument(args, "subnet"@) matches Some(list) && exists|i: int|
                0 <= i < items_of(list).len() && unwritten(#[trigger] items_of(list)[i])
        }),
    ensures
        cidr_left(call),
{
    reveal(cidr_left);
    reveal(flag_unsaid);
    let args = args_of(call);
    assert forall|q: Asked| (#[trigger] cidr_said(q, args)) is None by {
        let negate = meaning::flag(q, args, "negate"@, false);
        let field = field_of(q, args, "field"@);
        if argument(args, "subnet"@) is Some {
            let items = items_of(argument(args, "subnet"@)->0);
            if exists|i: int| 0 <= i < items.len() && unwritten(#[trigger] items[i]) {
                let i = choose|i: int| 0 <= i < items.len() && unwritten(#[trigger] items[i]);
                assert(settled(items[i]) ==> literal(q, items[i]) is None);
            }
        }
    }
}

/// Whether a switch says neither `true` nor `false`, whatever the vendor gives a parameter.
#[verifier::opaque]
pub(super) open spec fn flag_unsaid(call: Call, name: Text, left_out: bool) -> bool {
    forall|q: Asked| (#[trigger] meaning::flag(q, args_of(call), name, left_out)) is None
}

/// The same of the arguments as they were read.
proof fn lemma_none_named(args: Seq<(String, Arg)>, name: Text)
    requires
        forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).0@ != name,
    ensures
        opentide_cql::reading::first_named(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        assert(args[0].0@ != name);
        assert forall|i: int| 0 <= i < args.skip(1).len() implies (#[trigger] args.skip(1)[i]).0@
            != name by {
            assert(args.skip(1)[i] == args[i + 1]);
        }
        lemma_none_named(args.skip(1), name);
    }
}

/// Whether a predicate holds of a value where one of some patterns matches it.
spec fn one_matches(r: Predicate, of: Term, texts: Seq<String>, ignore: bool) -> bool {
    forall|q: Asked, w: World, s: Scope, v: Value|
        #![trigger q.env, worth(w, of, s, v)]
        q.env == w.env && worth(w, of, s, v) && one_string(v) ==> true_when(
            w,
            r,
            s,
            matches_one(q, v, texts, ignore),
        )
}

/// Whether one of some patterns matches a value.
spec fn matches_one(q: Asked, v: Value, texts: Seq<String>, ignore: bool) -> bool {
    exists|i: int|
        0 <= i < texts.len() && text_matches(v, (#[trigger] texts[i])@, ignoring(q, ignore))
}

/// The test that is made of some patterns is such a predicate.
proof fn lemma_one_matches(
    r: Predicate,
    of: Term,
    op: Op,
    letters: Choice<Case>,
    starred: bool,
    ignore: bool,
    values: Seq<Term>,
    texts: Seq<String>,
)
    requires
        asked_for(op, letters, starred),
        in_case(letters, ignore),
        values.len() == texts.len(),
        !starred ==> forall|i: int| 0 <= i < texts.len() ==> !(#[trigger] texts[i])@.contains('*'),
        forall|i: int|
            0 <= i < values.len() ==> #[trigger] is_pattern(values[i], texts[i]@, starred),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> made_so(p, of, op, values, as_texts(false, Truth::False)),
    ensures
        one_matches(r, of, texts, ignore),
{
    hide(text_matches);
    let patterns = texts.map_values(|x: String| x@);
    let told = Seq::new(values.len(), |j: int| text_of(values[j], texts[j]@, starred));
    assert forall|j: int|
        #![trigger told[j]]
        #![trigger patterns[j]]
        0 <= j < values.len() implies says_pattern(told[j], patterns[j], starred) && (!starred
        ==> !told[j].contains('*')) by {
        assert(is_pattern(values[j], texts[j]@, starred));
    }
    assert forall|q: Asked, w: World, s: Scope, v: Value|
        #![trigger q.env, worth(w, of, s, v)]
        q.env == w.env && worth(w, of, s, v) && one_string(v) implies true_when(
        w,
        r,
        s,
        matches_one(q, v, texts, ignore),
    ) by {
        assert forall|j: int| 0 <= j < values.len() implies worth(
            w,
            #[trigger] values[j],
            s,
            Value::Str(told[j]),
        ) by {
            assert(is_pattern(values[j], texts[j]@, starred));
        }
        lemma_any_text(q, w, s, r, of, op, letters, starred, ignore, values, told, patterns, v);
        let case = ignoring(q, ignore);
        let some = exists|j: int|
            0 <= j < patterns.len() && text_matches(v, #[trigger] patterns[j], case);
        assert(some == matches_one(q, v, texts, ignore)) by {
            if some {
                let j = choose|j: int|
                    0 <= j < patterns.len() && text_matches(v, #[trigger] patterns[j], case);
                assert(patterns[j] == texts[j]@);
            }
            if matches_one(q, v, texts, ignore) {
                let j = choose|j: int|
                    0 <= j < texts.len() && text_matches(v, (#[trigger] texts[j])@, case);
                assert(patterns[j] == texts[j]@);
            }
        }
    }
}

/// What `in()` is given, whatever the vendor gives a parameter: its field, its list and
/// whether it ignores case.
spec fn in_reads(call: Call, name: Text, list: Arg, ignore: bool) -> bool {
    let args = args_of(call);
    &&& forall|q: Asked| #[trigger] field_of(q, args, "field"@) == Some(name)
    &&& forall|q: Asked| #[trigger] meaning::flag(q, args, "ignoreCase"@, false) == Some(ignore)
    &&& argument(args, "values"@) == Some(list)
    &&& meaning::is_array(list)
}

/// The test that `in()` is written as holds where `in_said` does.
proof fn lemma_in(
    of: Place,
    call: Call,
    name: Text,
    list: Arg,
    texts: Seq<String>,
    ignore: bool,
    tested_term: Term,
    test: Predicate,
)
    requires
        in_reads(call, name, list, ignore),
        texts.len() == items_of(list).len(),
        texts.len() > 0,
        meaning::all_settled(items_of(list)),
        meaning::plain_field(args_of(call)),
        forall|i: int| 0 <= i < texts.len() ==> #[trigger] always(items_of(list)[i], texts[i]@),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> worth(w, tested_term, s, field(q, name)),
        one_matches(test, tested_term, texts, ignore),
    ensures
        passes_as(of, test, |q: Asked| in_said(q, args_of(call))),
{
    hide(text_matches);
    let args = args_of(call);
    let said = |q: Asked| in_said(q, args);
    let of_list = items_of(list);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies (said(
        q,
    ) matches Some(b) && true_when(w, test, s, b)) by {
        let v = field(q, name);
        lemma_field_seen(of, q, w, s, name);
        super::seen::lemma_seen(of, q, w, s);
        assert(field_of(q, args, "field"@) == Some(name));
        assert(meaning::flag(q, args, "ignoreCase"@, false) == Some(ignore));
        assert forall|j: int| 0 <= j < of_list.len() implies literal(q, #[trigger] of_list[j])
            == Some(texts[j]@) by {
            assert(always(of_list[j], texts[j]@));
        }
        assert(literals(q, of_list));
        let case = ignoring(q, ignore);
        let some = matches_one(q, v, texts, ignore);
        let b = exists|j: int|
            0 <= j < of_list.len() && text_matches(v, literal(q, #[trigger] of_list[j])->0, case);
        assert(some == b) by {
            if some {
                let j = choose|j: int|
                    0 <= j < texts.len() && text_matches(v, (#[trigger] texts[j])@, case);
                assert(literal(q, of_list[j]) == Some(texts[j]@));
            }
            if b {
                let j = choose|j: int|
                    0 <= j < of_list.len() && text_matches(
                        v,
                        literal(q, #[trigger] of_list[j])->0,
                        case,
                    );
                assert(literal(q, of_list[j]) == Some(texts[j]@));
            }
        }
        assert(said(q) == Some(b));
        assert(worth(w, tested_term, s, v));
        assert(q.env == w.env);
    }
}

/// What `cidr()` is given, whatever the vendor gives a parameter.
spec fn subnets_read(call: Call, name: Text, list: Arg, texts: Seq<String>) -> bool {
    let args = args_of(call);
    &&& forall|q: Asked| #[trigger] field_of(q, args, "field"@) == Some(name)
    &&& forall|q: Asked| #[trigger] meaning::flag(q, args, "negate"@, false) == Some(false)
    &&& argument(args, "column"@) is None
    &&& argument(args, "file"@) is None
    &&& argument(args, "subnet"@) == Some(list)
    &&& texts.len() == items_of(list).len()
    &&& texts.len() > 0
    &&& meaning::all_settled(items_of(list))
    &&& meaning::plain_field(args)
    &&& forall|i: int| 0 <= i < texts.len() ==> #[trigger] always(items_of(list)[i], texts[i]@)
}

/// The test that `cidr()` is written as holds where `cidr_said` does.
proof fn lemma_subnets(
    of: Place,
    call: Call,
    name: Text,
    list: Arg,
    texts: Seq<String>,
    values: Seq<Term>,
    tested_term: Term,
    how: How,
    test: Predicate,
)
    requires
        subnets_read(call, name, list, texts),
        values.len() == texts.len(),
        forall|i: int| 0 <= i < values.len() ==> #[trigger] is_pattern(values[i], texts[i]@, false),
        how == (How { converted: None, ..as_texts(false, Truth::False) }),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> worth(w, tested_term, s, field(q, name)),
        forall|p: means::Predicate| #[trigger]
            says(test.formal(), p) ==> made_so(p, tested_term, Op::Cidr, values, how),
    ensures
        passes_as(of, test, |q: Asked| cidr_said(q, args_of(call))),
{
    hide(compare);
    hide(in_network);
    let args = args_of(call);
    let said = |q: Asked| cidr_said(q, args);
    let told = Seq::new(values.len(), |j: int| Value::Str(texts[j]@));
    let of_list = items_of(list);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies (said(
        q,
    ) matches Some(b) && true_when(w, test, s, b)) by {
        let v = meaning::field(q, name);
        lemma_field_seen(of, q, w, s, name);
        assert(field_of(q, args, "field"@) == Some(name));
        assert(argument(args, "subnet"@) == Some(list));
        assert(meaning::flag(q, args, "negate"@, false) == Some(false));
        assert forall|j: int| 0 <= j < of_list.len() implies literal(q, #[trigger] of_list[j])
            == Some(texts[j]@) by {
            assert(always(of_list[j], texts[j]@));
        }
        assert(literals(q, of_list));
        let b = exists|j: int|
            0 <= j < of_list.len() && in_network(
                v,
                Value::Str(literal(q, #[trigger] of_list[j])->0),
            ) is True;
        assert(said(q) == Some(b));
        assert forall|j: int| 0 <= j < values.len() implies worth(
            w,
            #[trigger] values[j],
            s,
            told[j],
        ) by {
            assert(is_pattern(values[j], texts[j]@, false));
        }
        assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies tells(
            w,
            p,
            s,
            b,
        ) by {
            let t = p->Test_0;
            let case = taken(w.env, t.case);
            lemma_made_so_tells(w, p, tested_term, Op::Cidr, values, how, s, v, told);
            lemma_some_pass(w.env, w.module.tokenizers, t.op, case, how, v, told);
            assert forall|j: int| 0 <= j < told.len() implies (compare(
                w.env,
                w.module.tokenizers,
                asking(t.op, case, None),
                v,
                #[trigger] told[j],
            ) is True) == (in_network(v, Value::Str(literal(q, of_list[j])->0)) is True) by {
                assert(literal(q, of_list[j]) == Some(texts[j]@));
                lemma_network(w.env, w.module.tokenizers, case, v, texts[j]@);
            }
            let met = exists|j: int|
                0 <= j < told.len() && compare(
                    w.env,
                    w.module.tokenizers,
                    asking(t.op, case, None),
                    v,
                    #[trigger] told[j],
                ) is True;
            if b {
                let j = choose|j: int|
                    0 <= j < of_list.len() && in_network(
                        v,
                        Value::Str(literal(q, #[trigger] of_list[j])->0),
                    ) is True;
                assert(compare(
                    w.env,
                    w.module.tokenizers,
                    asking(t.op, case, None),
                    v,
                    told[j],
                ) is True);
                assert(met);
            }
            if met {
                let j = choose|j: int|
                    0 <= j < told.len() && compare(
                        w.env,
                        w.module.tokenizers,
                        asking(t.op, case, None),
                        v,
                        #[trigger] told[j],
                    ) is True;
                assert(in_network(v, Value::Str(literal(q, of_list[j])->0)) is True);
            }
        }
    }
}

/// Whether two patterns ask the same of every text, in every letter case.
spec fn asks_as(a: Text, b: Text) -> bool {
    forall|case: Case, t: Text| #[trigger]
        matched(t, meaning::pieces(a, case)) == matched(t, meaning::pieces(b, case))
}

/// Two such patterns match the same values.
proof fn lemma_asks_as(a: Text, b: Text, v: Value, case: Case)
    requires
        asks_as(a, b),
    ensures
        text_matches(v, a, case) == text_matches(v, b, case),
{
    if let Some(s) = as_text(v) {
        let t = fold(case, s);
        assert(matched(t, meaning::pieces(a, case)) == matched(t, meaning::pieces(b, case)));
    }
}

/// The same of some values.
proof fn lemma_asked_as(all: Seq<Value>, a: Text, b: Text, case: Case)
    requires
        asks_as(a, b),
    ensures
        some_matches(all, a, case) == some_matches(all, b, case),
{
    hide(text_matches);
    assert forall|i: int| 0 <= i < all.len() implies text_matches(#[trigger] all[i], a, case)
        == text_matches(all[i], b, case) by {
        lemma_asks_as(a, b, all[i], case);
    }
}

/// Whether a predicate holds of a row where a pattern matches a field.
spec fn finds_in(of: Place, p: Predicate, name: Text, written: Text, ignore: bool) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> true_when(
            w,
            p,
            s,
            text_matches(field(q, name), written, ignoring(q, ignore)),
        )
}

/// The test of a field by one pattern is such a predicate.
proof fn lemma_field_like(
    of: Place,
    name: Text,
    written: Text,
    ignore: bool,
    read: Term,
    texts: Seq<String>,
    first: Predicate,
    r: Predicate,
)
    requires
        texts.len() == 1,
        texts[0]@ == written,
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> worth(w, read, s, field(q, name)),
        one_matches(first, read, texts, ignore),
        forall|w: World, s: Scope, b: bool| #[trigger]
            true_when(w, first, s, b) ==> true_when(w, r, s, b),
    ensures
        finds_in(of, r, name, written, ignore),
{
    hide(text_matches);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies true_when(
        w,
        r,
        s,
        text_matches(field(q, name), written, ignoring(q, ignore)),
    ) by {
        let v = field(q, name);
        lemma_field_seen(of, q, w, s, name);
        super::seen::lemma_seen(of, q, w, s);
        assert(q.env == w.env && worth(w, read, s, v));
        assert(matches_one(q, v, texts, ignore) == text_matches(v, written, ignoring(q, ignore)))
            by {
            if text_matches(v, written, ignoring(q, ignore)) {
                assert(text_matches(v, texts[0]@, ignoring(q, ignore)));
            }
        }
        assert(true_when(w, first, s, matches_one(q, v, texts, ignore)));
    }
}

/// Whether a pattern matches one of some fields.
spec fn in_some(q: Asked, names: Seq<String>, written: Text, ignore: bool) -> bool {
    exists|j: int|
        0 <= j < names.len() && text_matches(
            field(q, (#[trigger] names[j])@),
            written,
            ignoring(q, ignore),
        )
}

/// The tests of some fields, put together, hold where one does.
proof fn lemma_either(
    of: Place,
    all: Seq<Predicate>,
    names: Seq<String>,
    written: Text,
    ignore: bool,
    single: bool,
    r: Predicate,
)
    requires
        all.len() == names.len(),
        forall|j: int|
            0 <= j < all.len() ==> finds_in(of, #[trigger] all[j], names[j]@, written, ignore),
        single ==> all.len() == 1 && r == all[0],
        !single ==> forall|w: World, here: Scope, hold: Seq<bool>| #[trigger]
            each_when(w, all, here, hold) ==> true_when(
                w,
                r,
                here,
                exists|i: int| 0 <= i < hold.len() && hold[i],
            ),
    ensures
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> true_when(w, r, s, in_some(q, names, written, ignore)),
{
    hide(text_matches);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies true_when(
        w,
        r,
        s,
        in_some(q, names, written, ignore),
    ) by {
        let case = ignoring(q, ignore);
        let hold = Seq::new(all.len(), |j: int| text_matches(field(q, names[j]@), written, case));
        assert forall|j: int| 0 <= j < all.len() implies true_when(
            w,
            #[trigger] all[j],
            s,
            hold[j],
        ) by {
            assert(finds_in(of, all[j], names[j]@, written, ignore));
        }
        let b = exists|i: int| 0 <= i < hold.len() && hold[i];
        assert(b == in_some(q, names, written, ignore)) by {
            if b {
                let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                assert(text_matches(field(q, names[i]@), written, case));
            }
            if in_some(q, names, written, ignore) {
                let j = choose|j: int|
                    0 <= j < names.len() && text_matches(
                        field(q, (#[trigger] names[j])@),
                        written,
                        case,
                    );
                assert(hold[j]);
            }
        }
        if single {
            assert(true_when(w, all[0], s, hold[0]));
            assert(b == hold[0]);
        } else {
            assert(each_when(w, all, s, hold));
        }
    }
}

/// What `wildcard()` is given, whatever the vendor gives a parameter.
spec fn wild_reads(call: Call, pattern: Text, ignore: bool, everything: bool) -> bool {
    let args = args_of(call);
    &&& argument(args, "pattern"@) matches Some(arg) && settled(arg)
    &&& forall|q: Asked| #[trigger] literal_of(q, args, "pattern"@) == Some(pattern)
    &&& forall|q: Asked| #[trigger] meaning::flag(q, args, "ignoreCase"@, false) == Some(ignore)
    &&& forall|q: Asked| #[trigger]
        meaning::flag(q, args, "includeEverythingOnAsterisk"@, false) == Some(everything)
}

/// The items of the field that `wildcard()` is given.
spec fn wild_fields(call: Call) -> Seq<Arg> {
    match argument(args_of(call), "field"@) {
        Some(arg) => items_of(arg),
        None => Seq::empty(),
    }
}

/// Whether an argument names this field whatever the vendor gives a parameter.
spec fn always_names(arg: Arg, name: Text) -> bool {
    forall|q: Asked| #[trigger] field_named(q, arg) == Some(name)
}

/// `wildcard()` of some fields holds where the pattern is in one of them.
proof fn lemma_wild_fields(
    of: Place,
    call: Call,
    pattern: Text,
    ignore: bool,
    everything: bool,
    names: Seq<String>,
    r: Predicate,
)
    requires
        wild_reads(call, pattern, ignore, everything),
        !(everything && pattern.len() > 0 && meaning::all_stars(pattern)),
        names.len() > 0,
        names.len() == wild_fields(call).len(),
        meaning::no_parameters(wild_fields(call)),
        forall|i: int|
            0 <= i < names.len() ==> #[trigger] always_names(wild_fields(call)[i], names[i]@),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> true_when(w, r, s, in_some(q, names, pattern, ignore)),
    ensures
        passes_as(of, r, |q: Asked| wildcard_said(q, args_of(call), call.at)),
{
    hide(text_matches);
    let args = args_of(call);
    let said = |q: Asked| wildcard_said(q, args, call.at);
    let items = wild_fields(call);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies (said(
        q,
    ) matches Some(b) && true_when(w, r, s, b)) by {
        let case = ignoring(q, ignore);
        assert(literal_of(q, args, "pattern"@) == Some(pattern));
        assert(meaning::flag(q, args, "ignoreCase"@, false) == Some(ignore));
        assert(meaning::flag(q, args, "includeEverythingOnAsterisk"@, false) == Some(everything));
        assert forall|i: int| 0 <= i < items.len() implies field_named(q, #[trigger] items[i])
            == Some(names[i]@) by {
            assert(always_names(items[i], names[i]@));
        }
        assert(meaning::fields(q, items));
        assert(argument(args, "field"@) is Some);
        assert(argument(args, "field"@) matches Some(arg) && items == items_of(arg));
        assert(items.len() != 0);
        let b = meaning::in_a_field(q, items, pattern, case);
        assert(said(q) == Some(b));
        assert(b == in_some(q, names, pattern, ignore)) by {
            if b {
                let i = choose|i: int|
                    0 <= i < items.len() && text_matches(
                        field(q, field_named(q, #[trigger] items[i])->0),
                        pattern,
                        case,
                    );
                assert(text_matches(field(q, names[i]@), pattern, case));
            }
            if in_some(q, names, pattern, ignore) {
                let j = choose|j: int|
                    0 <= j < names.len() && text_matches(
                        field(q, (#[trigger] names[j])@),
                        pattern,
                        case,
                    );
                assert(field_named(q, items[j]) == Some(names[j]@));
            }
        }
    }
}

/// `wildcard()` of what may be no field is the vendor's.
proof fn lemma_wild_unnamed(call: Call, pattern: Text, ignore: bool, everything: bool)
    requires
        wild_reads(call, pattern, ignore, everything),
        !(everything && pattern.len() > 0 && meaning::all_stars(pattern)),
        exists|i: int| 0 <= i < wild_fields(call).len() && unnamed(#[trigger] wild_fields(call)[i]),
    ensures
        forall|q: Asked| (#[trigger] wildcard_said(q, args_of(call), call.at)) is None,
{
    let items = wild_fields(call);
    let i = choose|i: int| 0 <= i < items.len() && unnamed(#[trigger] items[i]);
    let args = args_of(call);
    assert forall|q: Asked| (#[trigger] wildcard_said(q, args, call.at)) is None by {
        assert(literal_of(q, args, "pattern"@) == Some(pattern));
        assert(meaning::flag(q, args, "includeEverythingOnAsterisk"@, false) == Some(everything));
        assert(parameter_of(items[i]) is None ==> field_named(q, items[i]) is None);
    }
}

/// `wildcard()` of an event that is gone is the vendor's.
proof fn lemma_wild_gone(of: Place, call: Call, pattern: Text, ignore: bool, everything: bool)
    requires
        wild_reads(call, pattern, ignore, everything),
        !meaning::all_stars(pattern),
        wild_fields(call).len() == 0,
        of.cols.event is Lost,
    ensures
        leaves(of, call, "wildcard"@, |q: Asked| wildcard_said(q, args_of(call), call.at)),
{
    let args = args_of(call);
    let said = |q: Asked| wildcard_said(q, args, call.at);
    assert forall|q: Asked| q.cols == of.cols implies (#[trigger] said(q)) is None by {
        assert(literal_of(q, args, "pattern"@) == Some(pattern));
        assert(meaning::sent(q) is None);
    }
}

/// `wildcard()` of the pattern `*` and `includeEverythingOnAsterisk` holds of every event.
proof fn lemma_wild_all(of: Place, call: Call, pattern: Text, ignore: bool, r: Predicate)
    requires
        wild_reads(call, pattern, ignore, true),
        pattern.len() > 0 && meaning::all_stars(pattern),
        forall|w: World, s: Scope| #[trigger] true_when(w, r, s, true),
    ensures
        passes_as(of, r, |q: Asked| wildcard_said(q, args_of(call), call.at)),
{
    let args = args_of(call);
    let said = |q: Asked| wildcard_said(q, args, call.at);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies (said(
        q,
    ) matches Some(b) && true_when(w, r, s, b)) by {
        assert(literal_of(q, args, "pattern"@) == Some(pattern));
        assert(meaning::flag(q, args, "ignoreCase"@, false) == Some(ignore));
        assert(meaning::flag(q, args, "includeEverythingOnAsterisk"@, false) == Some(true));
        assert(said(q) == Some(true));
        assert(true_when(w, r, s, true));
    }
}

/// `wildcard()` of the pattern `*` and no field holds of every event, also of one that is
/// gone.
proof fn lemma_wild_stars(
    of: Place,
    call: Call,
    pattern: Text,
    ignore: bool,
    everything: bool,
    r: Predicate,
)
    requires
        wild_reads(call, pattern, ignore, everything),
        meaning::all_stars(pattern),
        wild_fields(call).len() == 0,
        forall|w: World, s: Scope| #[trigger] true_when(w, r, s, true),
    ensures
        passes_as(of, r, |q: Asked| wildcard_said(q, args_of(call), call.at)),
{
    let args = args_of(call);
    let said = |q: Asked| wildcard_said(q, args, call.at);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies (said(
        q,
    ) matches Some(b) && true_when(w, r, s, b)) by {
        assert(literal_of(q, args, "pattern"@) == Some(pattern));
        assert(meaning::flag(q, args, "ignoreCase"@, false) == Some(ignore));
        assert(meaning::flag(q, args, "includeEverythingOnAsterisk"@, false) == Some(everything));
        assert(said(q) == Some(true));
        assert(true_when(w, r, s, true));
    }
}

/// `wildcard()` of no field holds where the pattern is in the event.
proof fn lemma_wild_event(
    of: Place,
    call: Call,
    pattern: Text,
    ignore: bool,
    everything: bool,
    row: Term,
    written: Text,
    r: Predicate,
)
    requires
        wild_reads(call, pattern, ignore, everything),
        !(everything && pattern.len() > 0 && meaning::all_stars(pattern)),
        wild_fields(call).len() == 0,
        !(of.cols.event is Lost),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            of.sees(q, w, s) ==> worth(w, row, s, event_value(q)),
        asks_as(written, meaning::anywhere(pattern)),
        !meaning::all_stars(pattern),
        forall|q: Asked, w: World, s: Scope, v: Value|
            #![trigger q.env, worth(w, row, s, v)]
            q.env == w.env && worth(w, row, s, v) ==> true_when(
                w,
                r,
                s,
                some_matches(listed(one(v)), written, ignoring(q, ignore)),
            ),
    ensures
        passes_as(of, r, |q: Asked| wildcard_said(q, args_of(call), call.at)),
{
    hide(text_matches);
    let args = args_of(call);
    let said = |q: Asked| wildcard_said(q, args, call.at);
    let looked = meaning::anywhere(pattern);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies (said(
        q,
    ) matches Some(b) && true_when(w, r, s, b)) by {
        let case = ignoring(q, ignore);
        super::seen::lemma_seen(of, q, w, s);
        lemma_event_values(q);
        assert(literal_of(q, args, "pattern"@) == Some(pattern));
        assert(meaning::flag(q, args, "ignoreCase"@, false) == Some(ignore));
        assert(meaning::flag(q, args, "includeEverythingOnAsterisk"@, false) == Some(everything));
        let v = event_value(q);
        let all = listed(one(v));
        assert(said(q) == Some(some_matches(all, looked, case)));
        assert(worth(w, row, s, v));
        lemma_asked_as(all, written, looked, case);
    }
}

/// A search that ignores the case finds the pattern where `meaning` does.
proof fn lemma_searched_cased(
    q: Asked,
    w: World,
    s: Scope,
    r: Predicate,
    of: Term,
    op: Op,
    letters: Choice<Case>,
    given: Term,
    glob: Text,
    written: Text,
    v: Value,
)
    requires
        q.env == w.env,
        op == Op::Glob(letters, Wildcards::Star),
        in_case(letters, true),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> made_so(p, of, op, seq![given], as_texts(false, Truth::False)),
        worth(w, of, s, v),
        worth(w, given, s, Value::Str(glob)),
        says_pattern(glob, written, true),
    ensures
        true_when(w, r, s, some_matches(listed(one(v)), written, ignoring(q, true))),
{
    hide(compare);
    hide(text_matches);
    let values = seq![Value::Str(glob)];
    let all = listed(one(v));
    let holds = some_matches(all, written, ignoring(q, true));
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        holds,
    ) by {
        let t = p->Test_0;
        let case = taken(w.env, t.case);
        lemma_case_taken(op, letters, true, true, t, q);
        assert forall|i: int| 0 <= i < seq![given].len() implies worth(
            w,
            #[trigger] seq![given][i],
            s,
            values[i],
        ) by {}
        lemma_made_so_tells(w, p, of, op, seq![given], as_texts(false, Truth::False), s, v, values);
        lemma_any_passes(w.env, w.module.tokenizers, t.op, case, v, glob);
        assert forall|i: int| 0 <= i < all.len() implies (compare(
            w.env,
            w.module.tokenizers,
            asking(t.op, case, Some(As::Str)),
            #[trigger] all[i],
            Value::Str(glob),
        ) is True) == text_matches(all[i], written, case) by {
            lemma_cased(w.env, w.module.tokenizers, t.op, case, all[i], glob, written);
        }
    }
}

/// What the functions here may be given.
proof fn lemma_parameters()
    ensures
        meaning::is_filter("in"@) && meaning::is_filter("wildcard"@) && meaning::is_filter("cidr"@),
        forall|of: Text| #[trigger]
            meaning::is_parameter("in"@, of) ==> of == "field"@ || of == "values"@ || of
                == "ignoreCase"@,
        forall|of: Text| #[trigger]
            meaning::is_parameter("wildcard"@, of) ==> of == "field"@ || of == "pattern"@ || of
                == "ignoreCase"@ || of == "includeEverythingOnAsterisk"@,
        forall|of: Text| #[trigger]
            meaning::is_parameter("cidr"@, of) ==> of == "field"@ || of == "subnet"@ || of
                == "negate"@ || of == "column"@ || of == "file"@,
        meaning::is_parameter("cidr"@, "negate"@),
        meaning::is_parameter("in"@, "field"@),
        meaning::is_parameter("in"@, "values"@),
        meaning::is_parameter("in"@, "ignoreCase"@),
        meaning::is_parameter("wildcard"@, "field"@),
        meaning::is_parameter("wildcard"@, "pattern"@),
        meaning::is_parameter("wildcard"@, "ignoreCase"@),
        meaning::is_parameter("wildcard"@, "includeEverythingOnAsterisk"@),
        meaning::is_parameter("cidr"@, "field"@),
        meaning::is_parameter("cidr"@, "subnet"@),
        "field"@ != "negate"@ && "field"@ != "column"@ && "field"@ != "file"@,
        "subnet"@ != "negate"@ && "subnet"@ != "column"@ && "subnet"@ != "file"@,
        "negate"@ != "column"@ && "negate"@ != "file"@,
{
    reveal_strlit("test");
    reveal_strlit("in");
    reveal_strlit("cidr");
    reveal_strlit("wildcard");
    reveal_strlit("field");
    reveal_strlit("subnet");
    reveal_strlit("negate");
    reveal_strlit("column");
    reveal_strlit("file");
    assert("test"@[0] == 't' && "cidr"@[0] == 'c');
    assert("subnet"@[0] == 's' && "negate"@[0] == 'n' && "column"@[0] == 'c');
    assert("in"@.len() == 2 && "test"@.len() == 4 && "cidr"@.len() == 4 && "wildcard"@.len() == 8);
    assert("field"@.len() == 5 && "subnet"@.len() == 6 && "negate"@.len() == 6 && "column"@.len()
        == 6 && "file"@.len() == 4);
}

/// The arguments that a call is given are its filter's, where only those are given.
pub(super) proof fn lemma_binds(call: Call, name: Text, names: Seq<&str>)
    requires
        opentide_cql::reading::each_once(call.args@, names),
        meaning::is_filter(name),
        forall|k: int| 0 <= k < names.len() ==> meaning::is_parameter(name, (#[trigger] names[k])@),
    ensures
        meaning::binds(name, args_of(call)),
{
    let args = args_of(call);
    assert forall|i: int| 0 <= i < args.len() implies meaning::is_parameter(
        name,
        (#[trigger] args[i]).0,
    ) by {
        assert(args[i].0 == call.args@[i].0@);
    }
    assert forall|i: int, j: int| 0 <= i < j < args.len() implies (#[trigger] args[i]).0 != (
    #[trigger] args[j]).0 by {
        assert(args[i].0 == call.args@[i].0@);
        assert(args[j].0 == call.args@[j].0@);
    }
}

} // verus!
/// The text that an argument writes, whatever the vendor gives a parameter of a saved
/// search: `*` for one that nothing gives a value. The flag says it is one.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> always(*arg, of.0@) && settled(*arg),
        r is None ==> unwritten(*arg),
)]
pub(super) fn written(arg: &Arg) -> Option<(String, bool)> {
    let parameter = match &arg.is {
        Given::Expr(expr) => match &expr.is {
            Kind::Parameter(parameter) => Some(parameter),
            _ => None,
        },
        _ => None,
    };
    if let Some(parameter) = parameter {
        let any = match &parameter.default {
            Some(default) => default.as_str() == "*",
            None => true,
        };
        proof! { assert(parameter_of(*arg) == Some(*parameter)); }
        if !any {
            return None;
        }
        return Some(("*".to_owned(), true));
    }
    let text = arg.literal()?;
    proof! { assert(arg_written(*arg) == Some(text@)); }
    Some((text, false))
}

/// A `true` or `false` of a call, `left_out` where it has none.
#[verus_spec(r =>
    ensures
        r matches Some(on) ==> forall|q: Asked| #[trigger] meaning::flag(q, args_of(*call), name@, left_out) == Some(on),
        r is None ==> flag_unsaid(*call, name@, left_out),
)]
pub(super) fn turned_on(call: &Call, name: &str, left_out: bool) -> Option<bool> {
    proof! {
        reveal(flag_unsaid);
        reveal_strlit("true");
        reveal_strlit("false");
        assert("true"@.len() == 4 && "false"@.len() == 5);
    }
    let Some(arg) = given(call, name) else {
        return Some(left_out);
    };
    let (text, _) = written(arg)?;
    proof! {
        assert forall|q: Asked| #[trigger] meaning::flag(q, args_of(*call), name@, left_out) == (if text@ == "true"@ {
            Some(true)
        } else if text@ == "false"@ {
            Some(false)
        } else {
            None
        }) by {
            assert(literal(q, *arg) == Some(text@));
        }
    }
    if text.as_str() == "true" {
        Some(true)
    } else if text.as_str() == "false" {
        Some(false)
    } else {
        None
    }
}

/// The items of a list parameter as texts, with whether one is a parameter's `*`.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> of.0@.len() == items@.len() && of.1@.len() == items@.len()
            && forall|i: int| 0 <= i < items@.len() ==> #[trigger] always(*items@[i], of.0@[i]@) && settled(*items@[i]),
        r is None ==> exists|i: int| 0 <= i < items@.len() && unwritten(*(#[trigger] items@[i])),
)]
fn all_written(items: &[&Arg]) -> Option<(Vec<String>, Vec<ByteSpan>, bool)> {
    let mut places: Vec<ByteSpan> = Vec::new();
    let mut texts: Vec<String> = Vec::new();
    let mut parameter = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            texts@.len() == i,
            places@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] always(*items@[j], texts@[j]@) && settled(*items@[j]),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let (text, from) = written(items[i])?;
        texts.push(text);
        places.push(items[i].at);
        if from {
            parameter = true;
        }
        i += 1;
    }
    Some((texts, places, parameter))
}

/// What `in()` is given. "You have to include the square-brackets": what one value
/// without them is stays the vendor's.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> !call.stray && meaning::binds("in"@, args_of(*call))
            && in_reads(*call, of.0@, *of.1, of.2) && meaning::plain_field(args_of(*call)),
        r is None ==> call.stray || !meaning::binds("in"@, args_of(*call))
            || forall|q: Asked| (#[trigger] in_said(q, args_of(*call))) is None,
)]
fn in_given(call: &Call) -> Option<(String, &Arg, bool)> {
    let parameters = ["field", "values", "ignoreCase"];
    if !call.only(&parameters) {
        proof! {
            if !call.stray {
                lemma_in_only(*call, parameters@);
            }
        }
        return None;
    }
    proof! {
        lemma_parameters();
        lemma_binds(*call, "in"@, parameters@);
        reveal(flag_unsaid);
    }
    let Named::Field(field) = named(call, "field") else {
        return None;
    };
    let list = given(call, "values")?;
    items_in(list)?;
    let ignore = turned_on(call, "ignoreCase", false)?;
    Some((field, list, ignore))
}

/// What `cidr()` is given: its field, and the texts of its subnets with their places.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> !call.stray && meaning::binds("cidr"@, args_of(*call)) && subnets_read(*call, of.0@, argument(args_of(*call), "subnet"@)->0, of.1@)
            && of.2@.len() == of.1@.len(),
        r is None ==> cidr_left(*call),
)]
fn cidr_given(call: &Call) -> Option<(String, Vec<String>, Vec<ByteSpan>)> {
    let parameters = ["field", "subnet", "negate"];
    if !call.only(&parameters) {
        proof! {
            if call.stray {
                reveal(cidr_left);
            } else {
                lemma_cidr_only(*call, parameters@);
            }
        }
        return None;
    }
    // `negate` is deprecated, and what it does with a missing field is
    // not said; `!cidr()` is. `false` is what it is when left out.
    let Some(false) = turned_on(call, "negate", false) else {
        proof! { lemma_cidr_left(*call); }
        return None;
    };
    let Named::Field(field) = named(call, "field") else {
        proof! { lemma_cidr_left(*call); }
        return None;
    };
    let found = given(call, "subnet");
    proof! {
        if found is None {
            lemma_cidr_left(*call);
        }
    }
    let list = found?;
    let items = list.parts();
    proof! {
        assert(items@.map_values(|a: &Arg| *a) == items_of(*list));
        assert(items@.len() == items_of(*list).len());
    }
    let found = all_written(&items);
    proof! {
        if found is None {
            let i = choose|i: int| 0 <= i < items@.len() && unwritten(*(#[trigger] items@[i]));
            assert(items_of(*list)[i] == *items@[i]);
            lemma_cidr_left(*call);
        }
    }
    let (texts, places, _) = found?;
    if texts.is_empty() {
        proof! { lemma_cidr_left(*call); }
        return None;
    }
    proof! {
        lemma_parameters();
        lemma_binds(*call, "cidr"@, parameters@);
        lemma_not_given(*call, "column"@, parameters@);
        lemma_not_given(*call, "file"@, parameters@);
        assert forall|i: int| 0 <= i < items_of(*list).len() implies settled(#[trigger] items_of(*list)[i]) by {
            assert(items_of(*list)[i] == *items@[i]);
            assert(always(*items@[i], texts@[i]@));
        }
        assert forall|i: int| 0 <= i < texts@.len() implies #[trigger] always(items_of(*list)[i], texts@[i]@) by {
            assert(items_of(*list)[i] == *items@[i]);
        }
    }
    Some((field, texts, places))
}

/// What `wildcard()` is given: its pattern, whether that is a parameter's `*`, and its
/// two switches.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> !call.stray && meaning::binds("wildcard"@, args_of(*call))
            && wild_reads(*call, of.0@, of.2, of.3),
        r is None ==> call.stray || !meaning::binds("wildcard"@, args_of(*call))
            || forall|q: Asked| (#[trigger] wildcard_said(q, args_of(*call), call.at)) is None,
)]
fn wildcard_given(call: &Call) -> Option<(String, bool, bool, bool)> {
    let parameters = [
        "field",
        "pattern",
        "ignoreCase",
        "includeEverythingOnAsterisk",
    ];
    if !call.only(&parameters) {
        proof! {
            if !call.stray {
                lemma_wildcard_only(*call, parameters@);
            }
        }
        return None;
    }
    proof! {
        lemma_parameters();
        lemma_binds(*call, "wildcard"@, parameters@);
        reveal(flag_unsaid);
    }
    let arg = given(call, "pattern")?;
    let (pattern, parameter) = written(arg)?;
    let ignore = turned_on(call, "ignoreCase", false)?;
    let everything = turned_on(call, "includeEverythingOnAsterisk", false)?;
    proof! {
        assert forall|q: Asked| #[trigger] literal_of(q, args_of(*call), "pattern"@) == Some(pattern@) by {
            assert(literal(q, *arg) == Some(pattern@));
        }
    }
    Some((pattern, parameter, ignore, everything))
}

/// The fields that an argument names, one or an array of them.
#[verus_spec(r =>
    ensures
        r matches Some(names) ==> names@.len() == items_of(*list).len()
            && meaning::no_parameters(items_of(*list))
            && forall|i: int| 0 <= i < names@.len() ==> #[trigger] always_names(items_of(*list)[i], names@[i]@),
        r is None ==> exists|i: int| 0 <= i < items_of(*list).len() && unnamed(#[trigger] items_of(*list)[i]),
)]
fn fields_in(list: &Arg) -> Option<Vec<String>> {
    let items = list.parts();
    proof! {
        assert(items@.map_values(|a: &Arg| *a) == items_of(*list));
        assert(items@.len() == items_of(*list).len());
    }
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            names@.len() == i,
            items@.len() == items_of(*list).len(),
            items@.map_values(|a: &Arg| *a) == items_of(*list),
            forall|j: int| 0 <= j < i ==> #[trigger] always_names(*items@[j], names@[j]@),
            forall|j: int| 0 <= j < i ==> parameter_of(*(#[trigger] items@[j])) is None,
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof! { assert(items_of(*list)[i as int] == *items@[i as int]); }
        let Named::Field(name) = field_in(items[i]) else {
            proof! { assert(unnamed(items_of(*list)[i as int])); }
            return None;
        };
        proof! {
            assert forall|q: Asked| #[trigger] field_named(q, *items@[i as int]) == Some(name@) by {}
            assert(always_names(*items@[i as int], name@));
        }
        names.push(name);
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < names@.len() implies #[trigger] always_names(items_of(*list)[j], names@[j]@) by {
            assert(items_of(*list)[j] == *items@[j]);
        }
        assert forall|j: int| 0 <= j < items_of(*list).len() implies parameter_of(#[trigger] items_of(*list)[j]) is None by {
            assert(items_of(*list)[j] == *items@[j]);
        }
    }
    Some(names)
}

/// Whether a pattern is nothing but stars.
#[verus_spec(r => ensures r == meaning::all_stars(pattern@))]
fn only_stars(pattern: &str) -> bool {
    let letters = characters(pattern);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters@.len(),
            letters@ == pattern@,
            forall|j: int| 0 <= j < i ==> #[trigger] letters@[j] == '*',
        decreases letters@.len() - i,
    ))]
    while i < letters.len() {
        if letters[i] != '*' {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether one of some texts has a star.
#[verus_spec(r =>
    ensures
        !r ==> forall|i: int| 0 <= i < texts@.len() ==> !(#[trigger] texts@[i])@.contains('*'),
)]
fn any_starred(texts: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] texts@[j])@.contains('*'),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if has_char(&texts[i], '*') {
            return true;
        }
        i += 1;
    }
    false
}

/// The operator that asks for the whole of a text, or for a glob.
#[verus_spec(r =>
    requires
        in_case(case, ignore),
    ensures
        asked_for(r, case, starred),
)]
fn text_op(case: Choice<Case>, starred: bool, ignore: bool) -> Op {
    if starred {
        Op::Glob(case, Wildcards::Star)
    } else if ignore {
        Op::Eq(Some(case))
    } else {
        Op::Eq(None)
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// Texts as the values of a test, each at its place: as they are, or as globs of
    /// the module.
    #[verus_spec(r =>
        requires
            places@.len() == texts@.len(),
        ensures
            r@.len() == texts@.len(),
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] is_pattern(r@[i], texts@[i]@, globs),
    )]
    fn text_values(&self, places: &[ByteSpan], texts: &[String], globs: bool) -> Vec<Term> {
        let mut terms: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                places@.len() == texts@.len(),
                i <= texts@.len(),
                terms@.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] is_pattern(terms@[j], texts@[j]@, globs),
            decreases texts@.len() - i,
        ))]
        while i < texts.len() {
            let text = if globs {
                text::glob(&texts[i])
            } else {
                texts[i].clone()
            };
            let term = self.text_value(&text, places[i]);
            proof! {
                assert(says_pattern(text@, texts@[i as int]@, globs));
                assert(is_pattern(term, texts@[i as int]@, globs));
            }
            terms.push(term);
            i += 1;
        }
        terms
    }

    /// A text at its place.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(text@)),
    )]
    pub(super) fn text_value(&self, text: &str, at: ByteSpan) -> Term {
        let made = Term::text(text);
        let r = placed::term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(text@)) by {
                lemma_text_worth(w, r, s, text@);
            }
        }
        r
    }

    /// `in()`: "events in which the given field contains particular values", each a
    /// pattern of the whole value.
    #[verus_spec(r =>
        ensures
            r matches Some(p) ==> !call.stray && meaning::binds("in"@, args_of(*call))
                && passes_as(self.place(*cols), p, |q: Asked| in_said(q, args_of(*call))),
            r is None ==> leaves(self.place(*cols), *call, "in"@, |q: Asked| in_said(q, args_of(*call))),
    )]
    pub(super) fn in_values(&self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let (field, list, ignore) = in_given(call)?;
        let items = list.parts();
        proof! { assert(items@.map_values(|a: &Arg| *a) == items_of(*list)); }
        let found = all_written(&items);
        proof! {
            if found is None {
                let i = choose|i: int| 0 <= i < items@.len() && unwritten(*(#[trigger] items@[i]));
                assert(items_of(*list)[i] == *items@[i]);
                assert forall|q: Asked| (#[trigger] in_said(q, args_of(*call))) is None by {
                    assert(settled(items_of(*list)[i]) ==> literal(q, items_of(*list)[i]) is None);
                }
            }
        }
        let (texts, places, parameter) = found?;
        if texts.is_empty() {
            return None;
        }
        let read = self.read(&field, cols, call.at).0;
        proof_decl! { let ghost tested_term = read; }
        let test = self.any_of(read, &places, &texts, ignore);
        proof! {
            assert forall|i: int| 0 <= i < texts@.len() implies #[trigger] always(items_of(*list)[i], texts@[i]@) by {
                assert(items_of(*list)[i] == *items@[i]);
            }
            assert forall|i: int| 0 <= i < items_of(*list).len() implies settled(#[trigger] items_of(*list)[i]) by {
                assert(items_of(*list)[i] == *items@[i]);
                assert(always(*items@[i], texts@[i]@));
            }
            lemma_in(self.place(*cols), *call, field@, *list, texts@, ignore, tested_term, test);
        }
        Some(if parameter {
            self.by_default(test)
        } else {
            test
        })
    }

    /// The test of a value by some patterns, each of the whole of it, that holds where
    /// one of them matches.
    #[verus_spec(r =>
        requires
            places@.len() == texts@.len(),
        ensures
            get(r.formal(), "from"@) is None,
            one_matches(r, read, texts@, ignore),
    )]
    fn any_of(&self, read: Term, places: &[ByteSpan], texts: &[String], ignore: bool) -> Predicate {
        let starred = any_starred(texts);
        let terms = self.text_values(places, texts, starred);
        proof_decl! { let ghost values = terms@; }
        let case = self.case(ignore, "ignore_case");
        proof_decl! { let ghost letters = case; }
        let op = text_op(case, starred, ignore);
        proof_decl! { let ghost tested_term = read; }
        let r = text_test(read, op, terms, Truth::False);
        proof! {
            lemma_one_matches(r, tested_term, op, letters, starred, ignore, values, texts@);
        }
        r
    }

    /// The same test, with who wrote it beside it: nobody, where it is of a parameter
    /// that nothing gives a value.
    #[verus_spec(r =>
        requires
            get(test.formal(), "from"@) is None,
        ensures
            forall|w: World, s: Scope, b: bool| #[trigger] true_when(w, test, s, b) ==> true_when(w, r, s, b),
    )]
    fn by_default(&self, test: Predicate) -> Predicate {
        proof_decl! { let ghost made = test; }
        let r = test.from(From::Default);
        proof! {
            assert forall|w: World, s: Scope, b: bool| #[trigger] true_when(w, made, s, b) implies true_when(w, r, s, b) by {
                super::filter::lemma_as_marked(w, r, made, s, b);
            }
        }
        r
    }

    /// A test at its place, marked where a parameter that nothing gives a value wrote it.
    #[verus_spec(r =>
        requires
            get(test.formal(), "from"@) is None,
        ensures
            forall|w: World, s: Scope, b: bool| #[trigger] true_when(w, test, s, b) ==> true_when(w, r, s, b),
    )]
    fn settled(&self, test: Predicate, parameter: bool, at: ByteSpan) -> Predicate {
        let marked = if parameter {
            self.by_default(test)
        } else {
            test
        };
        put(&self.s, marked, at)
    }

    /// `cidr()`: "events in which the field is an address in one of the subnets".
    #[verus_spec(r =>
        ensures
            r matches Some(p) ==> !call.stray && meaning::binds("cidr"@, args_of(*call))
                && passes_as(self.place(*cols), p, |q: Asked| cidr_said(q, args_of(*call))),
            r is None ==> leaves(self.place(*cols), *call, "cidr"@, |q: Asked| cidr_said(q, args_of(*call))),
    )]
    pub(super) fn cidr(&self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let found = cidr_given(call);
        proof! {
            if found is None {
                reveal(cidr_left);
            }
        }
        let (field, texts, places) = found?;
        let terms = self.text_values(&places, &texts, false);
        proof_decl! { let ghost values = terms@; }
        let read = self.read(&field, cols, call.at).0;
        proof_decl! { let ghost tested_term = read; }
        let how = How {
            all: false,
            every: None,
            converted: None,
            negated: false,
            missing: Truth::False,
        };
        let test = tested(read, Op::Cidr, terms, how);
        proof! {
            lemma_subnets(self.place(*cols), *call, field@, argument(args_of(*call), "subnet"@)->0, texts@, values, tested_term, how, test);
        }
        Some(test)
    }

    /// What `wildcard()` looks for in an event: the pattern anywhere in it.
    #[verus_spec(r =>
        ensures
            asks_as(r@, meaning::anywhere(pattern@)),
    )]
    fn looked(pattern: &str) -> String {
        let letters = characters(pattern);
        let (from, to) = trimmed(letters.as_slice());
        let mut out = "*".to_owned();
        proof! { reveal_strlit("*"); }
        if from == to {
            proof! {
                assert(out@ =~= text::stars(1));
                assert(meaning::anywhere(pattern@) =~= text::stars((pattern@.len() + 2) as nat));
                assert forall|case: Case, t: Text| #[trigger] matched(t, meaning::pieces(out@, case)) == matched(t, meaning::pieces(meaning::anywhere(pattern@), case)) by {
                    text::lemma_asks_any(1, case);
                    text::lemma_asks_any((pattern@.len() + 2) as nat, case);
                }
            }
            return out;
        }
        let mut i = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= i <= to <= letters@.len(),
                out@ == text::stars(1) + letters@.subrange(from as int, i as int),
            decreases to - i,
        ))]
        while i < to {
            out.push(letters[i]);
            i += 1;
            proof! {
                assert(out@ =~= text::stars(1) + letters@.subrange(from as int, i as int));
            }
        }
        out.push('*');
        proof! {
            let core = letters@.subrange(from as int, to as int);
            assert(out@ =~= text::stars(1) + core + text::stars(1));
            lemma_trimmed(pattern@, from as int, to as int);
            assert forall|case: Case, t: Text| #[trigger] matched(t, meaning::pieces(out@, case)) == matched(t, meaning::pieces(meaning::anywhere(pattern@), case)) by {
                text::lemma_runs_ask_one((from + 1) as nat, core, (letters@.len() - to + 1) as nat, case);
            }
        }
        out
    }

    /// A pattern searched for in every value of the event, where the case is ignored.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, row, s, v)]
                q.env == w.env && worth(w, row, s, v) ==> true_when(w, r, s, some_matches(listed(one(v)), written@, ignoring(q, true))),
    )]
    fn searched(&self, row: Term, written: &str, at: ByteSpan) -> Predicate {
        let glob = text::glob(written);
        let value = self.text_value(&glob, at);
        let case = self.case(true, "ignore_case");
        proof_decl! { let ghost (tested_term, given, letters) = (row, value, case); }
        let op = Op::Glob(case, Wildcards::Star);
        let values = vec![value];
        proof_decl! { let ghost all = values@; }
        let r = text_test(row, op, values, Truth::False);
        proof! {
            assert(all =~= seq![given]);
            assert forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger q.env, worth(w, tested_term, s, v)]
                q.env == w.env && worth(w, tested_term, s, v) implies true_when(w, r, s, some_matches(listed(one(v)), written@, ignoring(q, true))) by {
                lemma_searched_cased(q, w, s, r, tested_term, op, letters, given, glob@, written@, v);
            }
        }
        r
    }

    /// `wildcard()`: a pattern in some fields, or anywhere in the event.
    #[verus_spec(r =>
        ensures
            r matches Some(p) ==> !call.stray && meaning::binds("wildcard"@, args_of(*call))
                && passes_as(self.place(*cols), p, |q: Asked| wildcard_said(q, args_of(*call), call.at)),
            r is None ==> leaves(self.place(*cols), *call, "wildcard"@, |q: Asked| wildcard_said(q, args_of(*call), call.at)),
    )]
    pub(super) fn wildcard(&self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let (pattern, parameter, ignore, everything) = wildcard_given(call)?;
        let stars = only_stars(&pattern);
        if everything && !pattern.is_empty() && stars {
            let r = placed::literal(&self.s, true, call.at);
            proof! { lemma_wild_all(self.place(*cols), *call, pattern@, ignore, r); }
            return Some(r);
        }
        let names = match given(call, "field") {
            Some(list) => {
                let found = fields_in(list);
                proof! {
                    if found is None {
                        assert(wild_fields(*call) == items_of(*list));
                        let i = choose|i: int| 0 <= i < items_of(*list).len() && unnamed(#[trigger] items_of(*list)[i]);
                        assert(unnamed(wild_fields(*call)[i]));
                        lemma_wild_unnamed(*call, pattern@, ignore, everything);
                    }
                }
                found?
            }
            None => Vec::new(),
        };
        if names.is_empty() {
            if stars {
                let r = placed::literal(&self.s, true, call.at);
                proof! { lemma_wild_stars(self.place(*cols), *call, pattern@, ignore, everything, r); }
                return Some(r);
            }
            let found = self.event(cols, call.at);
            proof! {
                if found is None {
                    lemma_wild_gone(self.place(*cols), *call, pattern@, ignore, everything);
                }
            }
            let row = found?;
            proof_decl! { let ghost tested_term = row; }
            let written = Self::looked(&pattern);
            let r = if ignore {
                self.searched(row, &written, call.at)
            } else {
                self.contains_row(row, &pattern, call.at)
            };
            proof! {
                if !ignore {
                    assert forall|q: Asked, w: World, s: Scope, v: Value|
                        #![trigger q.env, worth(w, tested_term, s, v)]
                        q.env == w.env && worth(w, tested_term, s, v) implies true_when(w, r, s, some_matches(listed(one(v)), written@, ignoring(q, false))) by {
                        lemma_asked_as(listed(one(v)), written@, meaning::anywhere(pattern@), Case::Exact);
                    }
                }
                lemma_wild_event(self.place(*cols), *call, pattern@, ignore, everything, tested_term, written@, r);
            }
            return Some(r);
        }
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                tests@.len() == i,
                forall|j: int| 0 <= j < i ==> finds_in(self.place(*cols), #[trigger] tests@[j], names@[j]@, pattern@, ignore),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let test = self.field_like(&names[i], &pattern, ignore, parameter, cols, call.at);
            tests.push(test);
            i += 1;
        }
        proof_decl! { let ghost all = tests@; }
        let single = tests.len() == 1;
        let r = if single {
            tests.pop()?
        } else {
            placed::any(&self.s, tests, call.at)
        };
        proof! {
            lemma_either(self.place(*cols), all, names@, pattern@, ignore, single, r);
            lemma_wild_fields(self.place(*cols), *call, pattern@, ignore, everything, names@, r);
        }
        Some(r)
    }

    /// The test of one field by a pattern.
    #[verus_spec(r =>
        ensures
            finds_in(self.place(*cols), r, name@, written@, ignore),
    )]
    fn field_like(
        &self,
        name: &str,
        written: &str,
        ignore: bool,
        parameter: bool,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        let read = self.read(name, cols, at).0;
        proof_decl! { let ghost tested_term = read; }
        let texts = [written.to_owned()];
        let made = self.any_of(read, &[at], &texts, ignore);
        proof_decl! { let ghost first = made; }
        let r = self.settled(made, parameter, at);
        proof! {
            assert(texts@[0]@ == written@);
            lemma_field_like(self.place(*cols), name@, written@, ignore, tested_term, texts@, first, r);
        }
        r
    }
}
