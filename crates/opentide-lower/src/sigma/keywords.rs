//! A list of keywords, which a rule searches for in the whole event, as a predicate.
//!
//! What is proved: it comes to what `meaning` says of the keywords for every event and every answer
//! to what Sigma leaves open, and is no predicate exactly where they say nothing that the language
//! defines.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Value, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::{lemma_flat, lemma_one_is_one};
#[cfg(verus_keep_ghost)]
use super::comes::{
    About, Each, Says, all_say, are_about, comes, keywords_say, lemma_comes_all, lemma_comes_put,
    lemma_comes_wider, lemma_known_comes, lemma_one_of, nth_say, outcomes, product_say,
};
use super::entry::put;
#[cfg(verus_keep_ghost)]
use super::entry::{Tells, known};
#[cfg(verus_keep_ghost)]
use super::given::is_said;
use super::given::{Said, said};
#[cfg(verus_keep_ghost)]
use super::kinds::fits;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, Several, Sym, What, as_syms, case_of, cased, cuts, escapable, event, event_values,
    has, has_case, is_keyword, is_plain, itself, keywords_have_meaning, keywords_in, one_keyword,
    open_end, open_start, parts, product_finds, readable, sort_of, stands_for, text_in, written,
};
#[cfg(verus_keep_ghost)]
use super::modifier::modifiers;
use super::modifier::{Modifier, Reading, read as read_modifiers};
use super::sort::{Kind, as_shown, case_in, constants, letter_case, operator, shape_in};
#[cfg(verus_keep_ghost)]
use super::sort::{all_sound, case_when, cased_as, is_written, lemma_like, lemma_picked, picked};
#[cfg(verus_keep_ghost)]
use super::sort::{shape_of, written_as};
#[cfg(verus_keep_ghost)]
use super::test::constant_is;
use super::unknown;
use super::value::Pattern;
#[cfg(verus_keep_ghost)]
use super::value::{one_shown, shown_as};
use super::what::{Cannot, Made, read, unsupported};
#[cfg(verus_keep_ghost)]
use super::what::{among, are, sound, what};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, compares, each as each_json, each_says, lemma_absent,
    lemma_plain_options, lemma_test, lemma_there, op_says, plainly, put_in, says, says_term,
};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    May, comes_to, lemma_open_comes, lemma_test_comes, lemma_wider, may_be, only,
    picked as candidate_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_row_gives, lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Dialect;
use crate::words::{As, Truth, WordPart};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, said as as_said, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, has_word};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::any;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Data, leaves, leaves_of, leaves_under, one, own};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Quantor};

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether some keywords are some things, each as its text, and no other.
#[verifier::opaque]
spec fn listing(all: Seq<Pattern>, of: Several) -> bool {
    &&& forall|i: int|
        0 <= i < all.len() ==> (#[trigger] all[i]).wf() && of(What::Text(all[i].syms()))
    &&& forall|w: What| #[trigger]
        of(w) ==> exists|i: int| 0 <= i < all.len() && w == What::Text((#[trigger] all[i]).syms())
}

/// Whether one value of the keywords says something that this language defines.
spec fn fine(of: Value, ms: Seq<Modifier>) -> bool {
    &&& readable(of.of, ms, Reading::Flags)
    &&& !parts(of.of, ms)
    &&& forall|w: What| #[trigger] stands_for(of.of, ms, Reading::Flags)(w) ==> is_keyword(w)
}

/// Whether some value of the event has one of the keywords anywhere in it.
spec fn anywhere_say(of: Several, exact: bool) -> Tells {
    |q: Asked| as_said(meaning::anywhere(q, of, exact))
}

/// Whether some value of the event has one of them as a word.
spec fn word_say(of: Several, exact: bool) -> Tells {
    |q: Asked| as_said(meaning::as_word(q, of, exact))
}

/// What a product says of the event and the keywords.
spec fn found_say(name: Text, of: Several) -> Says {
    |q: Asked| product_finds(q, name, of)
}

/// What one of the keywords says.
spec fn one_say(of: Several, contains: bool, exact: bool) -> Says {
    |q: Asked| one_keyword(q, of, contains, exact)
}

/// The second of the three readings: a word, where the rule does not say `contains`.
spec fn second_say(of: Several, contains: bool, exact: bool) -> Says {
    |q: Asked|
        if contains {
            only(as_said(meaning::anywhere(q, of, exact)))
        } else if forall|w: What| #[trigger] of(w) ==> is_plain(as_syms(w)) {
            only(as_said(meaning::as_word(q, of, exact)))
        } else {
            product_finds(q, "keyword in words"@, of)
        }
}

/// The one of three that the product's answer picks.
spec fn picks(name: Text, a: Says, b: Says, c: Says) -> Says {
    |q: Asked|
        if answer_of(q, name) == 0 {
            a(q)
        } else if answer_of(q, name) == 1 {
            b(q)
        } else {
            c(q)
        }
}

/// Which of three answers the product has.
spec fn answer_of(q: Asked, name: Text) -> int {
    meaning::answer(q, name, 3)
}

/// What each value of the keywords says, where every one has to be there.
spec fn value_say(values: Seq<Value>, ms: Seq<Modifier>) -> Each {
    |q: Asked, i: int|
        one_keyword(
            q,
            keywords_in(values, ms, i, i + 1),
            has(ms, Modifier::Contains),
            has(ms, Modifier::Cased),
        )
}

/// What a product is shown of some keywords: the event, and each as a rule would write it.
spec fn about_of(all: Seq<Pattern>) -> About {
    |q: Asked| seq![event(q)] + all.map_values(|p: Pattern| Data::Str(shown_as(p.syms())))
}

/// Whether an argument is a keyword as a rule would write it.
spec fn argument_of(of: Argument, keyword: Pattern) -> bool {
    of matches Argument::Of(x) && plainly(x.formal()) && constant_is(
        x,
        Data::Str(shown_as(keyword.syms())),
    )
}

/// What a rule writes for a value is read back as it.
proof fn lemma_read_back(of: Seq<Sym>)
    ensures
        written(shown_as(of)) == of,
{
    let none = Seq::<char>::empty();
    lemma_read_before(of, none);
    assert(shown_as(of) + none =~= shown_as(of));
    assert(of + written(none) =~= of);
}

/// The same with a text behind it, which is read apart from it.
proof fn lemma_read_before(of: Seq<Sym>, rest: Seq<char>)
    ensures
        written(shown_as(of) + rest) == of + written(rest),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(shown_as(of) + rest =~= rest);
        assert(of + written(rest) =~= written(rest));
    } else {
        let (less, last) = (of.drop_last(), of.last());
        let (first, all) = (one_shown(last), one_shown(last) + rest);
        lemma_read_before(less, all);
        assert(shown_as(of) + rest =~= shown_as(less) + all);
        assert(all.skip(first.len() as int) =~= rest);
        assert(written(all) =~= seq![last] + written(rest));
        assert(less + (seq![last] + written(rest)) =~= of + written(rest));
    }
}

/// Each of them is as a pattern should be.
proof fn lemma_listed(all: Seq<Pattern>, of: Several)
    requires
        listing(all, of),
    ensures
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).wf(),
{
    reveal(listing);
}

/// One of them is one of the things.
proof fn lemma_is_listed(all: Seq<Pattern>, of: Several, i: int)
    requires
        listing(all, of),
        0 <= i < all.len(),
    ensures
        of(What::Text(all[i].syms())),
{
    reveal(listing);
}

/// And each of the things is one of them.
proof fn lemma_in_list(all: Seq<Pattern>, of: Several, w: What) -> (i: int)
    requires
        listing(all, of),
        of(w),
    ensures
        0 <= i < all.len(),
        w == What::Text(all[i].syms()),
{
    reveal(listing);
    choose|i: int| 0 <= i < all.len() && w == What::Text((#[trigger] all[i]).syms())
}

/// No keywords are those of no value.
proof fn lemma_none(all: Seq<Pattern>, values: Seq<Value>, ms: Seq<Modifier>)
    requires
        all.len() == 0,
    ensures
        listing(all, keywords_in(values, ms, 0, 0)),
{
    reveal(listing);
}

/// Keywords of two ranges of values, one after the other, are those of both.
proof fn lemma_both(
    a: Seq<Pattern>,
    b: Seq<Pattern>,
    values: Seq<Value>,
    ms: Seq<Modifier>,
    from: int,
    mid: int,
    to: int,
)
    requires
        from <= mid <= to,
        listing(a, keywords_in(values, ms, from, mid)),
        listing(b, keywords_in(values, ms, mid, to)),
    ensures
        listing(a + b, keywords_in(values, ms, from, to)),
{
    reveal(listing);
    let (first, second) = (keywords_in(values, ms, from, mid), keywords_in(values, ms, mid, to));
    let (all, both) = (a + b, keywords_in(values, ms, from, to));
    assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).wf() && both(
        What::Text(all[i].syms()),
    ) by {
        let w = What::Text(all[i].syms());
        if i < a.len() {
            assert(all[i] == a[i]);
            assert(first(w));
            let (k, u) = choose|k: int, u: What|
                from <= k < mid && #[trigger] stands_for(values[k].of, ms, Reading::Flags)(u) && w
                    == What::Text(as_syms(u));
            assert(stands_for(values[k].of, ms, Reading::Flags)(u));
        } else {
            assert(all[i] == b[i - a.len()]);
            assert(second(w));
            let (k, u) = choose|k: int, u: What|
                mid <= k < to && #[trigger] stands_for(values[k].of, ms, Reading::Flags)(u) && w
                    == What::Text(as_syms(u));
            assert(stands_for(values[k].of, ms, Reading::Flags)(u));
        }
    }
    assert forall|w: What| #[trigger] both(w) implies exists|i: int|
        0 <= i < all.len() && w == What::Text((#[trigger] all[i]).syms()) by {
        let (k, u) = choose|k: int, u: What|
            from <= k < to && #[trigger] stands_for(values[k].of, ms, Reading::Flags)(u) && w
                == What::Text(as_syms(u));
        if k < mid {
            assert(stands_for(values[k].of, ms, Reading::Flags)(u));
            assert(first(w));
            let i = choose|i: int| 0 <= i < a.len() && w == What::Text((#[trigger] a[i]).syms());
            assert(all[i] == a[i]);
        } else {
            assert(stands_for(values[k].of, ms, Reading::Flags)(u));
            assert(second(w));
            let i = choose|i: int| 0 <= i < b.len() && w == What::Text((#[trigger] b[i]).syms());
            assert(all[a.len() + i] == b[i]);
        }
    }
}

/// Where every value is fine, the keywords have a meaning.
proof fn lemma_meant(values: Seq<Value>, ms: Seq<Modifier>)
    requires
        values.len() > 0,
        !(has(ms, Modifier::Exists)),
        !(has(ms, Modifier::Neq)),
        !meaning::asks_size(ms),
        forall|i: int| 0 <= i < values.len() ==> fine(#[trigger] values[i], ms),
    ensures
        keywords_have_meaning(values, ms),
{
    assert forall|i: int, w: What|
        0 <= i < values.len() && #[trigger] stands_for(values[i].of, ms, Reading::Flags)(
            w,
        ) implies is_keyword(w) by {
        assert(fine(values[i], ms));
    }
}

/// And where one is not, they have none.
proof fn lemma_unmeant(values: Seq<Value>, ms: Seq<Modifier>, i: int)
    requires
        0 <= i < values.len(),
        !fine(values[i], ms),
    ensures
        !keywords_have_meaning(values, ms),
{
    if keywords_have_meaning(values, ms) {
        assert(readable(values[i].of, ms, Reading::Flags));
        assert forall|w: What| #[trigger]
            stands_for(values[i].of, ms, Reading::Flags)(w) implies is_keyword(w) by {}
    }
}

/// Nothing that is under an event is a list or is missing.
proof fn lemma_leaves(v: Data)
    ensures
        forall|i: int|
            0 <= i < leaves(v).len() ==> !((#[trigger] leaves(v)[i]) is List) && !(leaves(
                v,
            )[i] is Missing),
    decreases v,
{
    match v {
        Data::List(items) => {
            let parts = leaves_of(items);
            assert forall|k: int, i: int| 0 <= k < parts.len() && 0 <= i < parts[k].len() implies !(
            (#[trigger] parts[k][i]) is List) && !(parts[k][i] is Missing) by {
                lemma_leaves(items[k]);
            }
            lemma_flat_leaves(parts);
        },
        Data::Map(items) => {
            let parts = leaves_under(items);
            assert forall|k: int, i: int| 0 <= k < parts.len() && 0 <= i < parts[k].len() implies !(
            (#[trigger] parts[k][i]) is List) && !(parts[k][i] is Missing) by {
                lemma_leaves(items[k].1);
            }
            lemma_flat_leaves(parts);
        },
        _ => {},
    }
}

/// What none of some lists has, all of them one after the other have not.
proof fn lemma_flat_leaves(of: Seq<Seq<Data>>)
    requires
        forall|k: int, i: int|
            0 <= k < of.len() && 0 <= i < of[k].len() ==> !((#[trigger] of[k][i]) is List) && !(
            of[k][i] is Missing),
    ensures
        forall|i: int|
            0 <= i < of.flatten().len() ==> !((#[trigger] of.flatten()[i]) is List) && !(
            of.flatten()[i] is Missing),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|k: int, i: int| 0 <= k < rest.len() && 0 <= i < rest[k].len() implies !((
        #[trigger] rest[k][i]) is List) && !(rest[k][i] is Missing) by {
            assert(rest[k] == of[k + 1]);
        }
        lemma_flat_leaves(rest);
        assert(of.flatten() =~= of.first() + rest.flatten());
        assert forall|i: int| 0 <= i < of.flatten().len() implies !((
        #[trigger] of.flatten()[i]) is List) && !(of.flatten()[i] is Missing) by {
            if i < of.first().len() {
                assert(of.flatten()[i] == of[0][i]);
            } else {
                assert(of.flatten()[i] == rest.flatten()[i - of.first().len()]);
            }
        }
    }
}

/// Whether a test of the whole event is read with these.
spec fn tests_row(p: means::Predicate, op: Op, values: Seq<Term>) -> bool {
    &&& p matches means::Predicate::Test(t)
    &&& t.test == means::Term::Row
    &&& op_says(op, t.op)
    &&& case_says(op, t.case)
    &&& t.values.len() == values.len()
    &&& forall|i: int|
        0 <= i < values.len() ==> says_term((#[trigger] values[i]).formal(), t.values[i])
    &&& t.matches == means::Choice::Set(Quantor::Any)
    &&& t.elements == means::Choice::Set(crate::words::Elements::Any)
    &&& t.negated == means::Choice::Set(false)
    &&& t.missing == means::Choice::Set(Truth::False)
    &&& t.both_missing == t.missing
    &&& t.convert == Some(means::Choice::Set(As::Str))
}

/// How such a test is read.
proof fn lemma_row_test(
    first: formal::Json,
    last: formal::Json,
    of: Term,
    op: Op,
    values: Seq<Term>,
    p: means::Predicate,
)
    requires
        forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> x == means::Term::Row,
        compares(first, of.formal(), op, each_json(values), Truth::False.formal()),
        put_in(first, "as"@, As::Str.formal(), last),
        says(last, p),
    ensures
        tests_row(p, op, values),
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written" "test"
        "op" "values" "missing" "case" "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    lemma_plain_options(first, of.formal(), op, each_json(values), Truth::False.formal());
    lemma_test(first, last, of.formal(), op, each_json(values), Truth::False.formal(), p);
    let t = p->Test_0;
    Truth::False.lemma_reads();
    As::Str.lemma_reads();
    let all = each_json(values)->List_0;
    assert forall|i: int| 0 <= i < values.len() implies says_term(
        (#[trigger] values[i]).formal(),
        t.values[i],
    ) by {
        assert(all[i] == values[i].formal());
    }
}

/// Whether one value is one of those that a test looks for.
#[verifier::opaque]
spec fn meets(e: Env, own: Map<Text, Text>, t: means::Test, a: Data, values: Seq<Data>) -> bool {
    exists|j: int| 0 <= j < values.len() && compare(e, own, t, a, #[trigger] values[j]) is True
}

/// Such a test is true where one of the values of the event meets one of its own, else false.
proof fn lemma_row_says(
    e: Env,
    own: Map<Text, Text>,
    t: means::Test,
    row: Seq<Data>,
    values: Seq<Data>,
    hit: spec_fn(Data) -> bool,
)
    requires
        t.matches == means::Choice::Set(Quantor::Any),
        t.elements == means::Choice::Set(crate::words::Elements::Any),
        t.negated == means::Choice::Set(false),
        t.missing == means::Choice::Set(Truth::False),
        forall|i: int|
            0 <= i < row.len() ==> !((#[trigger] row[i]) is List) && !(row[i] is Missing),
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
        forall|a: Data|
            !(a is List) && !(a is Missing) ==> #[trigger] meets(e, own, t, a, values) == hit(a),
    ensures
        test(e, own, t, Data::List(row), values) == as_said(
            exists|i: int| 0 <= i < row.len() && hit(#[trigger] row[i]),
        ),
{
    hide(compare);
    reveal(test);
    lemma_plain_values(values);
    let with = compared_with(values, taken(e, t.elements));
    // Written as `test` writes it, so that it is the same to the prover.
    let matching = |a: Data|
        {
            let each = with.map_values(|b: Data| compare(e, own, t, a, b));
            if taken(e, t.matches) is Any {
                any(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert forall|a: Data| !(a is List) && !(a is Missing) implies (#[trigger] matching(a) is True)
        == hit(a) by {
        lemma_one_meets(e, own, t, a, values);
    }
    let some = exists|i: int| 0 <= i < row.len() && hit(#[trigger] row[i]);
    if row.len() == 1 {
        assert(one(Data::List(row)) == one(row[0]));
        assert(one(row[0]) == row[0]);
        assert((matching(row[0]) is True) == hit(row[0]));
        assert(some == hit(row[0]));
    } else {
        assert(one(Data::List(row)) == Data::List(row));
        if row.len() > 0 {
            let each = row.map_values(matching);
            if some {
                let i = choose|i: int| 0 <= i < row.len() && hit(#[trigger] row[i]);
                assert(each[i] is True);
                assert(each.contains(Truth::True));
            }
            if each.contains(Truth::True) {
                let i = choose|i: int| 0 <= i < each.len() && each[i] == Truth::True;
                assert(hit(row[i]));
            }
        }
    }
}

/// `any` of what one value says beside each is true where one is.
proof fn lemma_one_meets(e: Env, own: Map<Text, Text>, t: means::Test, a: Data, values: Seq<Data>)
    ensures
        (any(values.map_values(|b: Data| compare(e, own, t, a, b))) is True) == meets(
            e,
            own,
            t,
            a,
            values,
        ),
{
    hide(compare);
    reveal(meets);
    let all = values.map_values(|b: Data| compare(e, own, t, a, b));
    if meets(e, own, t, a, values) {
        let j = choose|j: int|
            0 <= j < values.len() && compare(e, own, t, a, #[trigger] values[j]) is True;
        assert(all[j] == Truth::True);
        assert(all.contains(Truth::True));
    }
    if all.contains(Truth::True) {
        let j = choose|j: int| 0 <= j < all.len() && all[j] == Truth::True;
        assert(compare(e, own, t, a, values[j]) is True);
    }
}

/// Values that are no lists are what a test compares with.
proof fn lemma_plain_values(values: Seq<Data>)
    requires
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        compared_with(values, crate::words::Elements::Any) == values,
{
    lemma_flat(values);
    let each = values.map_values(
        |v: Data|
            match one(v) {
                Data::List(items) => if items.len() == 0 {
                    seq![Data::Missing]
                } else {
                    items
                },
                v => seq![v],
            },
    );
    assert forall|i: int| 0 <= i < values.len() implies one(#[trigger] values[i]) == values[i] by {}
    assert(each =~= values.map_values(|v: Data| opentide_semantics::value::listed(v)));
}

/// A test of the whole event against constants comes to whether some value of it is hit.
proof fn lemma_row_comes(
    q: Asked,
    w: World,
    r: Predicate,
    op: Op,
    terms: Seq<Term>,
    at: Scope,
    values: Seq<Data>,
    hit: spec_fn(Data) -> bool,
)
    requires
        w.env == q.env,
        w.module.tokenizers == q.own,
        at.row == q.row,
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> tests_row(p, op, terms),
        terms.len() == values.len(),
        forall|i: int| 0 <= i < terms.len() ==> constant_is(#[trigger] terms[i], values[i]),
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
        forall|t: means::Test, a: Data|
            t.convert == Some(means::Choice::Set(As::Str)) && op_says(op, t.op) && case_says(
                op,
                t.case,
            ) && !(a is List) && !(a is Missing) ==> #[trigger] meets(q.env, q.own, t, a, values)
                == hit(a),
    ensures
        may_be(
            w,
            r,
            at,
            only(
                as_said(
                    exists|i: int|
                        0 <= i < event_values(q).len() && hit(#[trigger] event_values(q)[i]),
                ),
            ),
        ),
{
    hide(compare);
    hide(meets);
    let row = event_values(q);
    let v = Data::List(row);
    let tells = as_said(
        exists|i: int| 0 <= i < event_values(q).len() && hit(#[trigger] event_values(q)[i]),
    );
    lemma_leaves(Data::Map(q.row.filter(|c: (Text, Data)| !own(c.0))));
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        only(tells),
    ) by {
        let t = p->Test_0;
        lemma_row_gives(w, at);
        assert(gives(w, t.test, at, v));
        assert forall|i: int| 0 <= i < values.len() implies gives(
            w,
            #[trigger] t.values[i],
            at,
            values[i],
        ) by {
            assert(says_term(terms[i].formal(), t.values[i]));
            assert(constant_is(terms[i], values[i]));
            crate::told::lemma_plain_gives(w, t.values[i], at, values[i]);
        }
        lemma_test_comes(w, t, at, v, values);
        lemma_row_says(q.env, q.own, t, row, values, hit);
    }
}

/// What a value of the event is hit by, where one of some keywords is anywhere in it.
spec fn has_one(q: Asked, of: Several, exact: bool) -> spec_fn(Data) -> bool {
    |a: Data|
        exists|w: What| #[trigger]
            of(w) && (as_text(a) matches Some(text) && meaning::is_like(
                text,
                open_end(open_start(as_syms(w))),
                case_of(q, of, exact),
            ))
}

/// The same where one is a word of it.
spec fn has_one_word(q: Asked, of: Several, exact: bool) -> spec_fn(Data) -> bool {
    |a: Data|
        exists|w: What| #[trigger]
            of(w) && (as_text(a) matches Some(text) && has_word(
                q.own,
                cuts(q),
                WordPart::Whole,
                fold(case_of(q, of, exact), text),
                fold(case_of(q, of, exact), text_in(as_syms(w))),
            ))
}

/// Whether each of some values is one of the keywords with a wildcard at each end.
spec fn opened_as(opened: Seq<Made>, all: Seq<Pattern>) -> bool {
    &&& opened.len() == all.len()
    &&& forall|i: int|
        0 <= i < opened.len() ==> ((#[trigger] opened[i]) matches Made::Text(p) && p.wf()
            && p.syms() == open_end(open_start(all[i].syms())))
}

/// Whether case can matter is what it was before the wildcards.
proof fn lemma_opened_case(of: Seq<Sym>)
    ensures
        has_case(What::Text(open_end(open_start(of)))) == has_case(What::Text(of)),
        open_end(open_start(of)).len() > 0,
{
    let first = open_start(of);
    let last = open_end(first);
    lemma_text_case(of);
    lemma_text_case(last);
    if exists|i: int| 0 <= i < of.len() && cased(#[trigger] of[i]) {
        let i = choose|i: int| 0 <= i < of.len() && cased(#[trigger] of[i]);
        let k = if of.len() > 0 && of[0] is Any {
            i
        } else {
            i + 1
        };
        assert(first[k] == of[i]);
        assert(last[k] == first[k]);
        assert(cased(last[k]));
    }
    if exists|i: int| 0 <= i < last.len() && cased(#[trigger] last[i]) {
        let i = choose|i: int| 0 <= i < last.len() && cased(#[trigger] last[i]);
        assert(i < first.len());
        assert(last[i] == first[i]);
        if of.len() > 0 && of[0] is Any {
            assert(cased(of[i]));
        } else {
            assert(i > 0);
            assert(first[i] == of[i - 1]);
            assert(cased(of[i - 1]));
        }
    }
}

/// Each text among the opened keywords is one of them.
proof fn lemma_their_text(opened: Seq<Made>, all: Seq<Pattern>, j: int)
    requires
        opened_as(opened, all),
        0 <= j < picked(opened, meaning::Sort::Texts).len(),
    ensures
        exists|i: int|
            0 <= i < all.len() && picked(opened, meaning::Sort::Texts)[j] == What::Text(
                open_end(open_start((#[trigger] all[i]).syms())),
            ),
{
    let sort = meaning::Sort::Texts;
    let of = picked(opened, sort);
    lemma_picked(opened, sort);
    assert(among(opened, of[j]));
    let i = choose|i: int| 0 <= i < opened.len() && what(#[trigger] opened[i]) == of[j];
    assert(of[j] == What::Text(open_end(open_start(all[i].syms()))));
}

/// And each of them is among the texts.
proof fn lemma_my_text(opened: Seq<Made>, all: Seq<Pattern>, i: int)
    requires
        opened_as(opened, all),
        0 <= i < all.len(),
    ensures
        exists|j: int|
            0 <= j < picked(opened, meaning::Sort::Texts).len() && #[trigger] picked(
                opened,
                meaning::Sort::Texts,
            )[j] == What::Text(open_end(open_start(all[i].syms()))),
{
    let sort = meaning::Sort::Texts;
    let of = picked(opened, sort);
    lemma_picked(opened, sort);
    let w = what(opened[i]);
    lemma_opened_case(all[i].syms());
    assert(among(opened, w));
    assert(sort_of(w) == sort);
    let j = choose|j: int| 0 <= j < of.len() && w == #[trigger] of[j];
    assert(of[j] == w);
}

/// The opened keywords are sound.
proof fn lemma_opened_sound(opened: Seq<Made>, all: Seq<Pattern>)
    requires
        opened_as(opened, all),
    ensures
        all_sound(opened),
{
    assert forall|i: int| 0 <= i < opened.len() implies sound(#[trigger] opened[i]) by {}
}

/// The letter case of the opened keywords is that of the keywords.
proof fn lemma_keyword_case(q: Asked, all: Seq<Pattern>, of: Several, exact: bool, some: bool)
    requires
        listing(all, of),
        some == exists|i: int|
            0 <= i < all.len() && has_case(What::Text((#[trigger] all[i]).syms())),
    ensures
        case_of(q, of, exact) == case_when(q, !exact && some),
{
    reveal(listing);
    if some {
        let i = choose|i: int|
            0 <= i < all.len() && has_case(What::Text((#[trigger] all[i]).syms()));
        let w = What::Text(all[i].syms());
        assert(of(w) && has_case(w));
    }
    if exists|w: What| #[trigger] of(w) && has_case(w) {
        let w = choose|w: What| #[trigger] of(w) && has_case(w);
        let i = choose|i: int| 0 <= i < all.len() && w == What::Text((#[trigger] all[i]).syms());
        assert(has_case(What::Text(all[i].syms())));
    }
}

/// Whether case is ignored, by the opened keywords or by the keywords.
proof fn lemma_opened_ignored(opened: Seq<Made>, all: Seq<Pattern>)
    requires
        opened_as(opened, all),
    ensures
        (exists|i: int|
            0 <= i < opened.len() && sort_of(what(#[trigger] opened[i])) is Texts && has_case(
                what(opened[i]),
            )) == (exists|i: int|
            0 <= i < all.len() && has_case(What::Text((#[trigger] all[i]).syms()))),
{
    if exists|i: int| 0 <= i < all.len() && has_case(What::Text((#[trigger] all[i]).syms())) {
        let i = choose|i: int|
            0 <= i < all.len() && has_case(What::Text((#[trigger] all[i]).syms()));
        lemma_opened_case(all[i].syms());
        assert(sort_of(what(opened[i])) is Texts && has_case(what(opened[i])));
    }
    if exists|i: int|
        0 <= i < opened.len() && sort_of(what(#[trigger] opened[i])) is Texts && has_case(
            what(opened[i]),
        ) {
        let i = choose|i: int|
            0 <= i < opened.len() && sort_of(what(#[trigger] opened[i])) is Texts && has_case(
                what(opened[i]),
            );
        lemma_opened_case(all[i].syms());
        assert(has_case(What::Text(all[i].syms())));
    }
}

/// The value of each constant of some texts.
spec fn constants_of(terms: Seq<Term>, of: Seq<What>, shape: super::value::Shape) -> Seq<Data> {
    Seq::new(
        terms.len(),
        |j: int| choose|v: Data| #[trigger] constant_is(terms[j], v) && written_as(v, of[j], shape),
    )
}

/// Each is what its constant is, and stands for its text.
proof fn lemma_constants_of(terms: Seq<Term>, of: Seq<What>, shape: super::value::Shape)
    requires
        terms.len() == of.len(),
        forall|j: int|
            0 <= j < terms.len() ==> is_written(
                #[trigger] terms[j],
                of[j],
                meaning::Sort::Texts,
                shape,
            ),
    ensures
        constants_of(terms, of, shape).len() == terms.len(),
        forall|j: int|
            0 <= j < terms.len() ==> constant_is(
                #[trigger] terms[j],
                constants_of(terms, of, shape)[j],
            ),
        forall|j: int|
            0 <= j < terms.len() ==> written_as(
                #[trigger] constants_of(terms, of, shape)[j],
                of[j],
                shape,
            ),
        forall|j: int|
            0 <= j < terms.len() ==> !((#[trigger] constants_of(terms, of, shape)[j]) is List),
{
    let values = constants_of(terms, of, shape);
    assert forall|j: int| 0 <= j < terms.len() implies constant_is(#[trigger] terms[j], values[j])
        && written_as(values[j], of[j], shape) by {
        assert(is_written(terms[j], of[j], meaning::Sort::Texts, shape));
    }
    assert forall|j: int| 0 <= j < terms.len() implies !((#[trigger] values[j]) is List)
        && written_as(values[j], of[j], shape) by {
        assert(constant_is(terms[j], values[j]));
    }
}

/// The test of the opened keywords comes to whether one of them is anywhere in the event.
proof fn lemma_anywhere(
    r: Predicate,
    op: Op,
    terms: Seq<Term>,
    opened: Seq<Made>,
    all: Seq<Pattern>,
    of: Several,
    shape: super::value::Shape,
    ignored: bool,
    exact: bool,
    dialect: Dialect,
)
    requires
        listing(all, of),
        opened_as(opened, all),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> tests_row(p, op, terms),
        terms.len() == picked(opened, meaning::Sort::Texts).len(),
        forall|j: int|
            0 <= j < terms.len() ==> is_written(
                #[trigger] terms[j],
                picked(opened, meaning::Sort::Texts)[j],
                meaning::Sort::Texts,
                shape,
            ),
        super::sort::is_shape(op, shape),
        forall|q: Asked| #[trigger] cased_as(q, op, case_when(q, ignored)),
        ignored == (!exact && exists|i: int|
            0 <= i < opened.len() && sort_of(what(#[trigger] opened[i])) is Texts && has_case(
                what(opened[i]),
            )),
    ensures
        known(r, dialect, anywhere_say(of, exact)),
{
    hide(cased_as);
    hide(compare);
    hide(meets);
    reveal(known);
    let theirs = picked(opened, meaning::Sort::Texts);
    lemma_opened_ignored(opened, all);
    lemma_constants_of(terms, theirs, shape);
    let values = constants_of(terms, theirs, shape);
    let some = exists|i: int|
        0 <= i < all.len() && has_case(What::Text((#[trigger] all[i]).syms()));
    let tells = anywhere_say(of, exact);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        only(tells(q)),
    ) by {
        let case = case_when(q, ignored);
        lemma_keyword_case(q, all, of, exact, some);
        let hit = has_one(q, of, exact);
        assert(cased_as(q, op, case));
        assert forall|t: means::Test, a: Data|
            t.convert == Some(means::Choice::Set(As::Str)) && op_says(op, t.op) && case_says(
                op,
                t.case,
            ) && !(a is List) && !(a is Missing) implies #[trigger] meets(
            q.env,
            q.own,
            t,
            a,
            values,
        ) == hit(a) by {
            lemma_meets_like(q, op, t, a, opened, all, of, values, shape, case);
        }
        lemma_row_comes(q, w, r, op, terms, at, values, hit);
        lemma_somewhere(q, of, exact);
    }
}

/// A value meets the constants of the opened keywords where one of the keywords is in it.
proof fn lemma_meets_like(
    q: Asked,
    op: Op,
    t: means::Test,
    a: Data,
    opened: Seq<Made>,
    all: Seq<Pattern>,
    of: Several,
    values: Seq<Data>,
    shape: super::value::Shape,
    case: Case,
)
    requires
        listing(all, of),
        opened_as(opened, all),
        t.convert == Some(means::Choice::Set(As::Str)),
        op_says(op, t.op),
        case_says(op, t.case),
        !(a is List),
        !(a is Missing),
        super::sort::is_shape(op, shape),
        cased_as(q, op, case),
        values.len() == picked(opened, meaning::Sort::Texts).len(),
        forall|j: int|
            0 <= j < values.len() ==> written_as(
                #[trigger] values[j],
                picked(opened, meaning::Sort::Texts)[j],
                shape,
            ),
    ensures
        meets(q.env, q.own, t, a, values) == exists|w: What| #[trigger]
            of(w) && (as_text(a) matches Some(text) && meaning::is_like(
                text,
                open_end(open_start(as_syms(w))),
                case,
            )),
{
    hide(compare);
    hide(meaning::is_like);
    hide(cased_as);
    let theirs = picked(opened, meaning::Sort::Texts);
    let there = exists|w: What| #[trigger]
        of(w) && (as_text(a) matches Some(text) && meaning::is_like(
            text,
            open_end(open_start(as_syms(w))),
            case,
        ));
    if meets(q.env, q.own, t, a, values) {
        reveal(meets);
        let j = choose|j: int|
            0 <= j < values.len() && compare(q.env, q.own, t, a, #[trigger] values[j]) is True;
        lemma_beside_one(q, op, t, a, values[j], theirs[j], shape, case);
        lemma_their_text(opened, all, j);
        let i = choose|i: int|
            0 <= i < all.len() && theirs[j] == What::Text(
                open_end(open_start((#[trigger] all[i]).syms())),
            );
        lemma_is_listed(all, of, i);
        let w = What::Text(all[i].syms());
        assert(as_syms(theirs[j]) == open_end(open_start(as_syms(w))));
        assert(of(w));
        assert(there);
    }
    if there {
        let w = choose|w: What| #[trigger]
            of(w) && (as_text(a) matches Some(text) && meaning::is_like(
                text,
                open_end(open_start(as_syms(w))),
                case,
            ));
        let i = lemma_in_list(all, of, w);
        lemma_my_text(opened, all, i);
        let j = choose|j: int|
            0 <= j < theirs.len() && #[trigger] theirs[j] == What::Text(
                open_end(open_start(all[i].syms())),
            );
        assert(as_syms(theirs[j]) == open_end(open_start(as_syms(w))));
        lemma_beside_one(q, op, t, a, values[j], theirs[j], shape, case);
        reveal(meets);
        assert(compare(q.env, q.own, t, a, values[j]) is True);
    }
}

/// One constant of an opened keyword is true beside a value where its text is in the value.
proof fn lemma_beside_one(
    q: Asked,
    op: Op,
    t: means::Test,
    a: Data,
    v: Data,
    of: What,
    shape: super::value::Shape,
    case: Case,
)
    requires
        t.convert == Some(means::Choice::Set(As::Str)),
        op_says(op, t.op),
        case_says(op, t.case),
        !(a is List),
        !(a is Missing),
        super::sort::is_shape(op, shape),
        cased_as(q, op, case),
        written_as(v, of, shape),
    ensures
        (compare(q.env, q.own, t, a, v) is True) == (as_text(a) matches Some(text)
            && meaning::is_like(text, as_syms(of), case)),
{
    hide(compare);
    hide(meaning::is_like);
    hide(cased_as);
    assert(one(a) == a);
    assert(!meaning::is_nothing(a));
    lemma_like(q, q.own, op, v, of, shape, case);
    lemma_stands(q, op, t, a, v, of, case);
}

/// What `stands` says of one value beside one constant.
proof fn lemma_stands(q: Asked, op: Op, t: means::Test, a: Data, v: Data, of: What, case: Case)
    requires
        super::test::stands(q, q.own, op, Some(As::Str), v, of, meaning::like(case)),
        t.convert == Some(means::Choice::Set(As::Str)),
        op_says(op, t.op),
        case_says(op, t.case),
    ensures
        compare(q.env, q.own, t, a, v) == meaning::like(case)(a, of),
{
    hide(compare);
    assert(super::test::converts(t, Some(As::Str)));
}

/// What some value of the event is hit by is what the meaning says of the event.
proof fn lemma_somewhere(q: Asked, of: Several, exact: bool)
    ensures
        meaning::anywhere(q, of, exact) == exists|i: int|
            0 <= i < event_values(q).len() && has_one(q, of, exact)(#[trigger] event_values(q)[i]),
{
    hide(meaning::is_like);
    hide(event_values);
    let hit = has_one(q, of, exact);
    let there = exists|i: int| 0 <= i < event_values(q).len() && hit(#[trigger] event_values(q)[i]);
    if meaning::anywhere(q, of, exact) {
        let (i, w) = choose|i: int, w: What|
            0 <= i < event_values(q).len() && #[trigger] of(w) && (as_text(
                #[trigger] event_values(q)[i],
            ) matches Some(text) && meaning::is_like(
                text,
                open_end(open_start(as_syms(w))),
                case_of(q, of, exact),
            ));
        assert(hit(event_values(q)[i]));
    }
    if there {
        let i = choose|i: int| 0 <= i < event_values(q).len() && hit(#[trigger] event_values(q)[i]);
        let a = event_values(q)[i];
        let w = choose|w: What| #[trigger]
            of(w) && (as_text(a) matches Some(text) && meaning::is_like(
                text,
                open_end(open_start(as_syms(w))),
                case_of(q, of, exact),
            ));
        assert(of(w));
    }
}

/// And of words.
proof fn lemma_somewhere_word(q: Asked, of: Several, exact: bool)
    ensures
        meaning::as_word(q, of, exact) == exists|i: int|
            0 <= i < event_values(q).len() && has_one_word(q, of, exact)(
                #[trigger] event_values(q)[i],
            ),
{
    hide(has_word);
    hide(event_values);
    let hit = has_one_word(q, of, exact);
    let there = exists|i: int| 0 <= i < event_values(q).len() && hit(#[trigger] event_values(q)[i]);
    let case = case_of(q, of, exact);
    if meaning::as_word(q, of, exact) {
        let (i, w) = choose|i: int, w: What|
            0 <= i < event_values(q).len() && #[trigger] of(w) && (as_text(
                #[trigger] event_values(q)[i],
            ) matches Some(text) && has_word(
                q.own,
                cuts(q),
                WordPart::Whole,
                fold(case, text),
                fold(case, text_in(as_syms(w))),
            ));
        assert(hit(event_values(q)[i]));
    }
    if there {
        let i = choose|i: int| 0 <= i < event_values(q).len() && hit(#[trigger] event_values(q)[i]);
        let a = event_values(q)[i];
        let w = choose|w: What| #[trigger]
            of(w) && (as_text(a) matches Some(text) && has_word(
                q.own,
                cuts(q),
                WordPart::Whole,
                fold(case, text),
                fold(case, text_in(as_syms(w))),
            ));
        assert(of(w));
    }
}

/// A name that may be any is read so.
proof fn lemma_any_name(why: crate::form::Unknown, c: means::Choice<Text>)
    requires
        form::name_option(crate::made::open_json(why, formal::Json::Str("any"@))) == Some(c),
    ensures
        c == means::Choice::Open(means::Open::<Text> { id: why.name(), candidates: None }),
{
    letters!["any" "open" "id" "reason" "example"];
    let of = crate::made::open_json(why, formal::Json::Str("any"@))->Object_0;
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
}

/// What a test of words says of one value beside a word.
proof fn lemma_word_meets(q: Asked, t: means::Test, a: Data, b: Text, case: Case)
    requires
        t.convert == Some(means::Choice::Set(As::Str)),
        t.op == means::Op::Word(
            means::Choice::Open(
                means::Open::<Text> { id: "sigma:keyword_words"@, candidates: None },
            ),
            means::Choice::Set(WordPart::Whole),
        ),
        taken(q.env, t.case) == case,
        !(a is List),
        !(a is Missing),
    ensures
        (compare(q.env, q.own, t, a, Data::Str(b)) is True) == (as_text(a) matches Some(text)
            && has_word(q.own, cuts(q), WordPart::Whole, fold(case, text), fold(case, b))),
{
    hide(has_word);
    reveal(opentide_semantics::test::on_texts);
    lemma_one_is_one(a);
    assert(one(a) == a);
    let v = Data::Str(b);
    assert(one(v) == v);
    assert(as_text(v) == Some(b));
}

/// What a test of words is read with.
proof fn lemma_words_op(t: means::Test, op: Op, why: crate::form::Unknown)
    requires
        why.name() == "sigma:"@ + "keyword_words"@,
        op_says(op, t.op),
        op matches Op::Word(case, tokenizer, part) && tokenizer.formal() == crate::made::open_json(
            why,
            formal::Json::Str("any"@),
        ) && part.formal() == WordPart::Whole.formal(),
    ensures
        t.op == means::Op::Word(
            means::Choice::Open(
                means::Open::<Text> { id: "sigma:keyword_words"@, candidates: None },
            ),
            means::Choice::Set(WordPart::Whole),
        ),
{
    letters!["sigma:" "keyword_words" "sigma:keyword_words"];
    assert("sigma:"@ + "keyword_words"@ =~= "sigma:keyword_words"@);
    WordPart::Whole.lemma_reads();
    let tokenizer = t.op->Word_0;
    lemma_any_name(why, tokenizer);
}

/// The test of the words comes to whether one of the keywords is a word of the event.
proof fn lemma_as_word(
    r: Predicate,
    op: Op,
    terms: Seq<Term>,
    all: Seq<Pattern>,
    of: Several,
    texts: Seq<Text>,
    why: crate::form::Unknown,
    ignored: bool,
    exact: bool,
    dialect: Dialect,
)
    requires
        listing(all, of),
        texts.len() == all.len(),
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).syms() == itself(texts[i]),
        terms.len() == texts.len(),
        forall|i: int|
            0 <= i < terms.len() ==> constant_is(#[trigger] terms[i], Data::Str(texts[i])),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> tests_row(p, op, terms),
        why.name() == "sigma:"@ + "keyword_words"@,
        op matches Op::Word(case, tokenizer, part) && tokenizer.formal() == crate::made::open_json(
            why,
            formal::Json::Str("any"@),
        ) && part.formal() == WordPart::Whole.formal(),
        forall|q: Asked| #[trigger] cased_as(q, op, case_when(q, ignored)),
        ignored == (!exact && exists|i: int|
            0 <= i < all.len() && has_case(What::Text((#[trigger] all[i]).syms()))),
    ensures
        known(r, dialect, word_say(of, exact)),
{
    hide(compare);
    hide(has_word);
    reveal(known);
    let some = exists|i: int|
        0 <= i < all.len() && has_case(What::Text((#[trigger] all[i]).syms()));
    let values = texts.map_values(|b: Text| Data::Str(b));
    let tells = word_say(of, exact);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        only(tells(q)),
    ) by {
        let case = case_when(q, ignored);
        lemma_keyword_case(q, all, of, exact, some);
        let hit = has_one_word(q, of, exact);
        assert(cased_as(q, op, case));
        assert forall|t: means::Test, a: Data|
            t.convert == Some(means::Choice::Set(As::Str)) && op_says(op, t.op) && case_says(
                op,
                t.case,
            ) && !(a is List) && !(a is Missing) implies #[trigger] meets(
            q.env,
            q.own,
            t,
            a,
            values,
        ) == hit(a) by {
            lemma_words_op(t, op, why);
            assert(taken(q.env, t.case) == case);
            lemma_meets_word(q, t, a, all, of, texts, case);
        }
        lemma_row_comes(q, w, r, op, terms, at, values, hit);
        lemma_somewhere_word(q, of, exact);
    }
}

/// A value meets the words where one of the keywords is a word of it.
proof fn lemma_meets_word(
    q: Asked,
    t: means::Test,
    a: Data,
    all: Seq<Pattern>,
    of: Several,
    texts: Seq<Text>,
    case: Case,
)
    requires
        listing(all, of),
        texts.len() == all.len(),
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).syms() == itself(texts[i]),
        t.convert == Some(means::Choice::Set(As::Str)),
        t.op == means::Op::Word(
            means::Choice::Open(
                means::Open::<Text> { id: "sigma:keyword_words"@, candidates: None },
            ),
            means::Choice::Set(WordPart::Whole),
        ),
        taken(q.env, t.case) == case,
        !(a is List),
        !(a is Missing),
    ensures
        meets(q.env, q.own, t, a, texts.map_values(|b: Text| Data::Str(b))) == exists|w: What|
         #[trigger]
            of(w) && (as_text(a) matches Some(text) && has_word(
                q.own,
                cuts(q),
                WordPart::Whole,
                fold(case, text),
                fold(case, text_in(as_syms(w))),
            )),
{
    hide(compare);
    hide(has_word);
    reveal(meets);
    reveal(listing);
    let values = texts.map_values(|b: Text| Data::Str(b));
    let there = exists|w: What| #[trigger]
        of(w) && (as_text(a) matches Some(text) && has_word(
            q.own,
            cuts(q),
            WordPart::Whole,
            fold(case, text),
            fold(case, text_in(as_syms(w))),
        ));
    assert forall|i: int| 0 <= i < all.len() implies text_in((#[trigger] all[i]).syms())
        == texts[i] by {
        assert(text_in(itself(texts[i])) =~= texts[i]);
    }
    if meets(q.env, q.own, t, a, values) {
        let j = choose|j: int|
            0 <= j < values.len() && compare(q.env, q.own, t, a, #[trigger] values[j]) is True;
        lemma_word_meets(q, t, a, texts[j], case);
        let w = What::Text(all[j].syms());
        assert(of(w));
        assert(text_in(all[j].syms()) == texts[j]);
        assert(there);
    }
    if there {
        let w = choose|w: What| #[trigger]
            of(w) && (as_text(a) matches Some(text) && has_word(
                q.own,
                cuts(q),
                WordPart::Whole,
                fold(case, text),
                fold(case, text_in(as_syms(w))),
            ));
        let i = choose|i: int| 0 <= i < all.len() && w == What::Text((#[trigger] all[i]).syms());
        assert(text_in(all[i].syms()) == texts[i]);
        lemma_word_meets(q, t, a, texts[i], case);
        assert(values[i] == Data::Str(texts[i]));
        assert(compare(q.env, q.own, t, a, values[i]) is True);
    }
}

/// A product is shown the event and the keywords, so what it says of them is what it finds.
proof fn lemma_about(q: Asked, all: Seq<Pattern>, of: Several)
    requires
        listing(all, of),
    ensures
        meaning::about_keywords(q, of, about_of(all)(q)),
{
    reveal(listing);
    let about = about_of(all)(q);
    assert forall|i: int| 0 < i < about.len() implies ((#[trigger] about[i]) matches Data::Str(text)
        && of(What::Text(written(text)))) by {
        let p = all[i - 1];
        assert(about[i] == Data::Str(shown_as(p.syms())));
        lemma_read_back(p.syms());
    }
    assert forall|w: What| #[trigger] of(w) implies exists|i: int|
        0 < i < about.len() && ((#[trigger] about[i]) matches Data::Str(text) && w == What::Text(
            written(text),
        )) by {
        let k = choose|k: int| 0 <= k < all.len() && w == What::Text((#[trigger] all[k]).syms());
        assert(about[k + 1] == Data::Str(shown_as(all[k].syms())));
        lemma_read_back(all[k].syms());
    }
}

/// The arguments of such a question are what it is about.
proof fn lemma_shown_to(args: Seq<Argument>, all: Seq<Pattern>, dialect: Dialect)
    requires
        args.len() == all.len() + 1,
        args[0] == Argument::Row,
        forall|i: int| 0 <= i < all.len() ==> argument_of(#[trigger] args[i + 1], all[i]),
    ensures
        are_about(args, dialect, about_of(all)),
{
    reveal(are_about);
    let about = about_of(all);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies {
        &&& args.len() == about(q).len()
        &&& forall|i: int|
            0 <= i < args.len() ==> super::comes::argument_worth(
                w,
                #[trigger] args[i],
                at,
                about(q)[i],
            )
    } by {
        assert forall|i: int| 0 <= i < args.len() implies super::comes::argument_worth(
            w,
            #[trigger] args[i],
            at,
            about(q)[i],
        ) by {
            if i > 0 {
                let k = i - 1;
                assert(argument_of(args[k + 1], all[k]));
                let x = match args[i] {
                    Argument::Of(x) => x,
                    _ => arbitrary(),
                };
                let text = shown_as(all[k].syms());
                assert(about(q)[i] == Data::Str(text));
                lemma_text_worth(w, x, at, text);
            }
        }
    }
}

/// One of three predicates comes to what the candidate that is taken comes to.
proof fn lemma_three(
    w: World,
    r: Predicate,
    of: Seq<Predicate>,
    name: Text,
    at: Scope,
    may: Seq<May>,
)
    requires
        of.len() == 3,
        may.len() == 3,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(open) && open.id == name && (
            open.candidates matches Some(ps) && each_says(of, ps))),
        may_be(w, of[0], at, may[0]),
        may_be(w, of[1], at, may[1]),
        may_be(w, of[2], at, may[2]),
    ensures
        may_be(w, r, at, may[candidate_of(w.env, name, 3)]),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        may[candidate_of(w.env, name, 3)],
    ) by {
        let open = p->Open_0;
        let ps = open.candidates->0;
        assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]) && says(
            of[2].formal(),
            ps[2],
        ));
        lemma_open_comes(w, open, at, may);
    }
}

/// The open predicate of three comes to what the product's answer picks.
proof fn lemma_picks(
    r: Predicate,
    of: Seq<Predicate>,
    why: crate::form::Unknown,
    name: Text,
    dialect: Dialect,
    a: Says,
    b: Says,
    c: Says,
)
    requires
        why.name() == "sigma:"@ + name,
        of.len() == 3,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(open) && open.id == why.name()
                && (open.candidates matches Some(ps) && each_says(of, ps))),
        comes(of[0], dialect, a),
        comes(of[1], dialect, b),
        comes(of[2], dialect, c),
    ensures
        comes(r, dialect, picks(name, a, b, c)),
{
    reveal(comes);
    let all = picks(name, a, b, c);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        all(q),
    ) by {
        let may = seq![a(q), b(q), c(q)];
        assert(may_be(w, of[0], at, a(q)));
        assert(may_be(w, of[1], at, b(q)));
        assert(may_be(w, of[2], at, c(q)));
        lemma_three(w, r, of, why.name(), at, may);
        let n = candidate_of(w.env, why.name(), 3);
        assert(n == answer_of(q, name));
        assert(may[n] == all(q));
    }
}

/// What the three readings say is what one keyword says.
proof fn lemma_three_readings(
    r: Predicate,
    of: Several,
    contains: bool,
    exact: bool,
    dialect: Dialect,
)
    requires
        comes(
            r,
            dialect,
            picks(
                "keywords"@,
                anywhere_comes(of, exact),
                second_say(of, contains, exact),
                found_say("keyword in the log's text"@, of),
            ),
        ),
    ensures
        comes(r, dialect, one_say(of, contains, exact)),
{
    let a = picks(
        "keywords"@,
        anywhere_comes(of, exact),
        second_say(of, contains, exact),
        found_say("keyword in the log's text"@, of),
    );
    let b = one_say(of, contains, exact);
    assert forall|q: Asked, f: Fate<Truth>| q.regex == dialect && #[trigger] a(q)(f) implies b(q)(
        f,
    ) by {}
    lemma_comes_wider(r, dialect, a, b);
}

/// What the first reading comes to.
spec fn anywhere_comes(of: Several, exact: bool) -> Says {
    |q: Asked| only(anywhere_say(of, exact)(q))
}

} // verus!
/// What each keyword stands for.
#[verus_spec(r =>
    requires
        ms@ == modifiers(words@),
    ensures
        match r {
            Ok(groups) => {
                &&& groups@.len() == values@.len()
                &&& forall|i: int| 0 <= i < values@.len() ==> fine(#[trigger] values@[i], ms@)
                &&& forall|i: int|
                    0 <= i < groups@.len() ==> listing(
                        (#[trigger] groups@[i])@,
                        keywords_in(values@, ms@, i, i + 1),
                    )
            },
            Err(_) => exists|i: int| 0 <= i < values@.len() && !fine(#[trigger] values@[i], ms@),
        },
)]
fn patterns(
    values: &[Value],
    words: &[Word],
    ms: &[Modifier],
) -> Result<Vec<Vec<Pattern>>, Cannot> {
    let mut out: Vec<Vec<Pattern>> = Vec::with_capacity(values.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= values@.len(),
            ms@ == modifiers(words@),
            out@.len() == n,
            forall|i: int| 0 <= i < n ==> fine(#[trigger] values@[i], ms@),
            forall|i: int|
                0 <= i < n ==> listing((#[trigger] out@[i])@, keywords_in(values@, ms@, i, i + 1)),
        decreases values@.len() - n
    ))]
    while n < values.len() {
        let (all, parted) = match read(&values[n].of, words, ms, Reading::Flags) {
            Ok(read) => read,
            Err(cannot) => {
                proof! { assert(!fine(values@[n as int], ms@)); }
                return Err(cannot);
            }
        };
        // Both readings of a dash would be one of six.
        if parted {
            proof! { assert(!fine(values@[n as int], ms@)); }
            return Err(unsupported("windash"));
        }
        let texts = match texts(&all) {
            Ok(texts) => texts,
            Err(cannot) => {
                proof! { lemma_no_keyword(values@, ms@, n as int, all@); }
                return Err(cannot);
            }
        };
        proof! { lemma_group(values@, ms@, n as int, all@, texts@); }
        out.push(texts);
        n += 1;
    }
    Ok(out)
}

verus! {

/// A value that stands for what is no keyword says nothing that is defined.
proof fn lemma_no_keyword(values: Seq<Value>, ms: Seq<Modifier>, n: int, all: Seq<Made>)
    requires
        0 <= n < values.len(),
        are(all, stands_for(values[n].of, ms, Reading::Flags)),
        exists|i: int| 0 <= i < all.len() && !is_keyword(what(#[trigger] all[i])),
    ensures
        !fine(values[n], ms),
{
    let i = choose|i: int| 0 <= i < all.len() && !is_keyword(what(#[trigger] all[i]));
    let w = what(all[i]);
    assert(among(all, w));
    assert(stands_for(values[n].of, ms, Reading::Flags)(w));
}

/// The texts of what one value stands for are its keywords.
proof fn lemma_group(
    values: Seq<Value>,
    ms: Seq<Modifier>,
    n: int,
    all: Seq<Made>,
    texts: Seq<Pattern>,
)
    requires
        0 <= n < values.len(),
        readable(values[n].of, ms, Reading::Flags),
        !parts(values[n].of, ms),
        are(all, stands_for(values[n].of, ms, Reading::Flags)),
        texts.len() == all.len(),
        forall|i: int|
            0 <= i < all.len() ==> (#[trigger] texts[i]).wf() && is_keyword(what(all[i]))
                && texts[i].syms() == as_syms(what(all[i])),
    ensures
        fine(values[n], ms),
        listing(texts, keywords_in(values, ms, n, n + 1)),
{
    reveal(listing);
    let one = stands_for(values[n].of, ms, Reading::Flags);
    let of = keywords_in(values, ms, n, n + 1);
    assert forall|w: What| #[trigger] one(w) implies is_keyword(w) by {
        assert(among(all, w));
        let i = choose|i: int| 0 <= i < all.len() && what(#[trigger] all[i]) == w;
        assert(texts[i].wf());
    }
    assert forall|i: int| 0 <= i < texts.len() implies (#[trigger] texts[i]).wf() && of(
        What::Text(texts[i].syms()),
    ) by {
        let u = what(all[i]);
        assert(among(all, u));
        assert(one(u));
        assert(stands_for(values[n].of, ms, Reading::Flags)(u));
    }
    assert forall|w: What| #[trigger] of(w) implies exists|i: int|
        0 <= i < texts.len() && w == What::Text((#[trigger] texts[i]).syms()) by {
        let (k, u) = choose|k: int, u: What|
            n <= k < n + 1 && #[trigger] stands_for(values[k].of, ms, Reading::Flags)(u) && w
                == What::Text(as_syms(u));
        assert(one(u));
        assert(among(all, u));
        let i = choose|i: int| 0 <= i < all.len() && what(#[trigger] all[i]) == u;
        assert(texts[i].wf());
        assert(w == What::Text(texts[i].syms()));
    }
}

} // verus!
/// The texts among some values, which all have to be.
#[verus_spec(r =>
    requires
        all_sound(all@),
    ensures
        match r {
            Ok(out) => {
                &&& out@.len() == all@.len()
                &&& forall|i: int|
                    0 <= i < all@.len() ==> (#[trigger] out@[i]).wf() && is_keyword(what(all@[i]))
                        && out@[i].syms() == as_syms(what(all@[i]))
            },
            Err(_) => exists|i: int| 0 <= i < all@.len() && !is_keyword(what(#[trigger] all@[i])),
        },
)]
fn texts(all: &[Made]) -> Result<Vec<Pattern>, Cannot> {
    let mut out: Vec<Pattern> = Vec::with_capacity(all.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            all_sound(all@),
            out@.len() == n,
            forall|i: int|
                0 <= i < n ==> (#[trigger] out@[i]).wf() && is_keyword(what(all@[i]))
                    && out@[i].syms() == as_syms(what(all@[i])),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        proof! { assert(sound(all@[n as int])); }
        match &all[n] {
            Made::Text(p) if !p.is_empty() => out.push(p.again()),
            Made::Number(of) => out.push(Pattern::plain(&as_shown(of))),
            _ => {
                proof! { assert(!is_keyword(what(all@[n as int]))); }
                return Err(unsupported("keywords"));
            }
        }
        n += 1;
    }
    Ok(out)
}

/// One of some texts anywhere in a value of the event.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(of): Ghost<Several>,
    requires
        listing(all@, of),
    ensures
        known(r, dialect, anywhere_say(of, exact)),
)]
fn anywhere(all: &[Pattern], exact: bool) -> Predicate {
    let mut opened: Vec<Made> = Vec::with_capacity(all.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            listing(all@, of),
            opened_as(opened@, all@.take(n as int)),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        proof! { lemma_listed(all@, of); }
        opened.push(Made::Text(all[n].again().open_start().open_end()));
        n += 1;
    }
    proof! {
        assert(all@.take(n as int) =~= all@);
        lemma_opened_sound(opened@, all@);
    }
    let shape = shape_in(&opened);
    let ignored = !exact && case_in(&opened);
    let op = operator(shape, ignored);
    let terms = constants(&opened, Kind::Texts, shape);
    let row = Term::row();
    proof_decl! { let ghost (row_is, op_is, terms_are) = (row, op, terms@); }
    let first = Predicate::test(row, op, terms, Truth::False);
    proof_decl! { let ghost first_is = first.formal(); }
    let r = first.converted(As::Str);
    proof! {
        assert forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) implies tests_row(p, op_is, terms_are) by {
            lemma_row_test(first_is, r.formal(), row_is, op_is, terms_are, p);
        }
        lemma_anywhere(r, op_is, terms_are, opened@, all@, of, shape, ignored, exact, dialect);
    }
    r
}

/// One of some texts as a word of a value of the event; nothing where one has a wildcard.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(of): Ghost<Several>,
    requires
        listing(all@, of),
    ensures
        match r {
            Some(r) => {
                &&& forall|w: What| #[trigger] of(w) ==> is_plain(as_syms(w))
                &&& known(r, dialect, word_say(of, exact))
            },
            None => !forall|w: What| #[trigger] of(w) ==> is_plain(as_syms(w)),
        },
)]
fn as_word(all: &[Pattern], exact: bool) -> Option<Predicate> {
    let mut terms = Vec::with_capacity(all.len());
    let mut cased = false;
    let mut n = 0;
    proof_decl! { let ghost mut texts: Seq<Text> = Seq::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            listing(all@, of),
            texts.len() == n,
            terms@.len() == n,
            forall|i: int| 0 <= i < n ==> (#[trigger] all@[i]).syms() == itself(texts[i]),
            forall|i: int| 0 <= i < n ==> constant_is(#[trigger] terms@[i], Data::Str(texts[i])),
            cased == exists|i: int| 0 <= i < n && has_case(What::Text((#[trigger] all@[i]).syms())),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        proof! { lemma_listed(all@, of); }
        let plain = all[n].as_plain();
        proof! {
            if plain is None {
                lemma_not_plain(all@, of, n as int);
            }
        }
        let text = plain?;
        let has = all[n].has_case();
        proof! {
            let w = What::Text(all@[n as int].syms());
            lemma_text_case(all@[n as int].syms());
            assert(has == has_case(w));
            if cased {
                let i = choose|i: int|
                    0 <= i < n && has_case(What::Text((#[trigger] all@[i]).syms()));
                assert(has_case(What::Text(all@[i].syms())));
            }
        }
        cased = cased || has;
        terms.push(Term::text(text));
        proof! { texts = texts.push(text@); }
        n += 1;
    }
    proof! { lemma_all_plain(all@, of, texts); }
    let ignored = !exact && cased;
    let case = letter_case(ignored, false);
    let why = unknown("keyword_words");
    let op = Op::Word(case, Choice::any(&why), WordPart::Whole);
    proof! {
        assert forall|q: Asked| #[trigger] cased_as(q, op, case_when(q, ignored)) by {}
    }
    let row = Term::row();
    proof_decl! { let ghost (row_is, op_is, terms_are) = (row, op, terms@); }
    let first = Predicate::test(row, op, terms, Truth::False);
    proof_decl! { let ghost first_is = first.formal(); }
    let r = first.converted(As::Str);
    proof! {
        assert forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) implies tests_row(p, op_is, terms_are) by {
            lemma_row_test(first_is, r.formal(), row_is, op_is, terms_are, p);
        }
        lemma_as_word(r, op_is, terms_are, all@, of, texts, why, ignored, exact, dialect);
    }
    Some(r)
}

verus! {

/// Whether case can matter for a text is whether one of its characters has one.
proof fn lemma_text_case(of: Seq<Sym>)
    ensures
        has_case(What::Text(of)) == exists|i: int| 0 <= i < of.len() && cased(#[trigger] of[i]),
{
    if exists|i: int| 0 <= i < of.len() && cased(#[trigger] of[i]) {
        let i = choose|i: int| 0 <= i < of.len() && cased(#[trigger] of[i]);
        let p = What::Text(of)->Text_0;
        assert(p == of);
        assert(cased(p[i]));
        assert(has_case(What::Text(of)));
    }
    if has_case(What::Text(of)) {
        let p = What::Text(of)->Text_0;
        assert(p == of);
        let i = choose|i: int| 0 <= i < p.len() && cased(#[trigger] p[i]);
        assert(cased(of[i]));
    }
}

/// Keywords that are all texts are plain.
proof fn lemma_all_plain(all: Seq<Pattern>, of: Several, texts: Seq<Text>)
    requires
        listing(all, of),
        texts.len() == all.len(),
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).syms() == itself(texts[i]),
    ensures
        forall|w: What| #[trigger] of(w) ==> is_plain(as_syms(w)),
{
    reveal(listing);
    assert forall|w: What| #[trigger] of(w) implies is_plain(as_syms(w)) by {
        let i = choose|i: int| 0 <= i < all.len() && w == What::Text((#[trigger] all[i]).syms());
        assert(all[i].syms() == itself(texts[i]));
    }
}

/// A keyword with a wildcard is not plain.
proof fn lemma_not_plain(all: Seq<Pattern>, of: Several, n: int)
    requires
        listing(all, of),
        0 <= n < all.len(),
        exists|i: int| 0 <= i < all[n].syms().len() && !((#[trigger] all[n].syms()[i]) is Is),
    ensures
        !forall|w: What| #[trigger] of(w) ==> is_plain(as_syms(w)),
{
    reveal(listing);
    let w = What::Text(all[n].syms());
    assert(of(w));
    assert(!is_plain(as_syms(w)));
}

} // verus!
/// What only a product can say of some texts and an event.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(of): Ghost<Several>,
    requires
        listing(all@, of),
    ensures
        comes(r, dialect, found_say(name@, of)),
)]
fn asked(s: &Session<'_>, name: &str, all: &[Pattern], at: ByteSpan) -> Predicate {
    let mut args = vec![Argument::Row];
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            args@.len() == n + 1,
            args@[0] == Argument::Row,
            forall|i: int| 0 <= i < n ==> argument_of(#[trigger] args@[i + 1], all@[i]),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        let shown = all[n].glob();
        let term = Term::text(&shown);
        proof! { assert(argument_of(Argument::Of(term), all@[n as int])); }
        args.push(Argument::Of(term));
        n += 1;
    }
    proof! {
        assert(all@.take(n as int) =~= all@);
        lemma_shown_to(args@, all@, dialect);
    }
    let of_these = Boxed::new(name, Why::Unsupported, args);
    proof_with!(Ghost(dialect), Ghost(about_of(all@)));
    let r = super::comes::asked(s, of_these, at);
    proof! {
        let (a, b) = (product_say(name@, about_of(all@)), found_say(name@, of));
        assert forall|q: Asked, f: Fate<Truth>|
            q.regex == dialect && #[trigger] a(q)(f) implies b(q)(f) by {
            lemma_about(q, all@, of);
        }
        lemma_comes_wider(r, dialect, a, b);
    }
    r
}

/// One of some keywords in the event: in a value of it, as a word of one, or in the log's text.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(of): Ghost<Several>,
    requires
        listing(all@, of),
    ensures
        comes(r, dialect, one_say(of, says.contains, says.cased)),
)]
fn one_of(s: &Session<'_>, all: &[Pattern], says: &Said, at: ByteSpan) -> Predicate {
    proof_decl! { let ghost second = second_say(of, says.contains, says.cased); }
    let word = if says.contains {
        proof_with!(Ghost(dialect), Ghost(of));
        let r = anywhere(all, says.cased);
        proof! {
            lemma_known_comes(r, dialect, anywhere_say(of, says.cased), second);
        }
        r
    } else {
        proof_with!(Ghost(dialect), Ghost(of));
        let word = as_word(all, says.cased);
        match word {
            Some(word) => {
                proof! { lemma_known_comes(word, dialect, word_say(of, says.cased), second); }
                word
            }
            None => {
                proof_with!(Ghost(dialect), Ghost(of));
                let r = asked(s, "keyword in words", all, at);
                proof! {
                    lemma_comes_wider(r, dialect, found_say("keyword in words"@, of), second);
                }
                r
            }
        }
    };
    proof_with!(Ghost(dialect), Ghost(of));
    let first = anywhere(all, says.cased);
    proof! {
        let tells = anywhere_say(of, says.cased);
        lemma_known_comes(first, dialect, tells, anywhere_comes(of, says.cased));
    }
    proof_with!(Ghost(dialect), Ghost(of));
    let last = asked(s, "keyword in the log's text", all, at);
    let why = unknown("keywords");
    let three = vec![first, word, last];
    proof_decl! { let ghost three_are = three@; }
    let r = Predicate::one_of(&why, three);
    proof! {
        lemma_picks(
            r,
            three_are,
            why,
            "keywords"@,
            dialect,
            anywhere_comes(of, says.cased),
            second,
            found_say("keyword in the log's text"@, of),
        );
        lemma_three_readings(r, of, says.contains, says.cased, dialect);
    }
    r
}

/// Some keywords as a predicate: one of them, or with `all` every one.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
    ensures
        match r {
            Ok(p) => keywords_have_meaning(values@, modifiers(words@))
                && comes(p, dialect, keywords_say(values@, modifiers(words@))),
            Err(_) => !keywords_have_meaning(values@, modifiers(words@)),
        },
)]
pub(super) fn searched(
    s: &Session<'_>,
    values: &[Value],
    words: &[Word],
    at: ByteSpan,
) -> Result<Predicate, Cannot> {
    let ms = read_modifiers(words);
    let says = said(&ms);
    if says.exists
        || says.negated
        || says.size.is_some()
        || says.part.is_some()
        || values.is_empty()
    {
        return Err(unsupported("keywords"));
    }
    let groups = match patterns(values, words, &ms) {
        Ok(groups) => groups,
        Err(cannot) => {
            proof! {
                let i = choose|i: int| 0 <= i < values@.len() && !fine(#[trigger] values@[i], ms@);
                lemma_unmeant(values@, ms@, i);
            }
            return Err(cannot);
        }
    };
    proof! { lemma_meant(values@, ms@); }
    if says.every && groups.len() > 1 {
        let mut all = Vec::with_capacity(groups.len());
        let mut n = 0;
        proof_decl! { let ghost each = value_say(values@, ms@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= groups@.len(),
                groups@.len() == values@.len(),
                is_said(says, ms@),
                each == value_say(values@, ms@),
                forall|i: int|
                    0 <= i < groups@.len() ==> listing(
                        (#[trigger] groups@[i])@,
                        keywords_in(values@, ms@, i, i + 1),
                    ),
                all@.len() == n,
                forall|i: int| 0 <= i < n ==> comes(#[trigger] all@[i], dialect, nth_say(each, i)),
            decreases groups@.len() - n
        ))]
        while n < groups.len() {
            proof_decl! { let ghost of = keywords_in(values@, ms@, n as int, n + 1); }
            proof! { assert(listing(groups@[n as int]@, of)); }
            proof_with!(Ghost(dialect), Ghost(of));
            let one = one_of(s, &groups[n], &says, values[n].at);
            let placed = put(s, one, values[n].at);
            proof! {
                let a = one_say(of, says.contains, says.cased);
                lemma_comes_put(placed, one, dialect, a);
                lemma_comes_wider(placed, dialect, a, nth_say(each, n as int));
            }
            all.push(placed);
            n += 1;
        }
        proof_decl! { let ghost parts_are = all@; }
        let r = Predicate::all(all);
        proof! { lemma_all_values(r, parts_are, values@, ms@, dialect); }
        return Ok(r);
    }
    let mut all: Vec<Pattern> = Vec::new();
    proof_decl! { let ghost given = groups@; }
    proof! { lemma_none(all@, values@, ms@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            given.len() == values@.len(),
            forall|i: int|
                0 <= i < given.len() ==> listing(
                    (#[trigger] given[i])@,
                    keywords_in(values@, ms@, i, i + 1),
                ),
            listing(all@, keywords_in(values@, ms@, 0, iter.index())),
    ))]
    for group in groups {
        let mut group = group;
        proof_decl! { let ghost (before, more) = (all@, group@); }
        all.append(&mut group);
        proof! {
            let n = iter.index() as int;
            assert(listing(given[n]@, keywords_in(values@, ms@, n, n + 1)));
            lemma_both(before, more, values@, ms@, 0, n, n + 1);
            assert(all@ =~= before + more);
        }
    }
    proof_decl! { let ghost of = keywords_in(values@, ms@, 0, values@.len() as int); }
    proof_with!(Ghost(dialect), Ghost(of));
    let r = one_of(s, &all, &says, at);
    proof! { lemma_one_or_alone(r, values@, ms@, dialect); }
    Ok(r)
}

verus! {

/// All of the predicates of the values say what the keywords do with `all`.
proof fn lemma_all_values(
    r: Predicate,
    parts: Seq<Predicate>,
    values: Seq<Value>,
    ms: Seq<Modifier>,
    dialect: Dialect,
)
    requires
        has(ms, Modifier::All),
        parts.len() == values.len(),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(parts, ps)),
        forall|i: int|
            0 <= i < parts.len() ==> comes(
                #[trigger] parts[i],
                dialect,
                nth_say(value_say(values, ms), i),
            ),
    ensures
        comes(r, dialect, keywords_say(values, ms)),
{
    let each = value_say(values, ms);
    lemma_comes_all(r, parts, dialect, each);
    let (a, b) = (all_say(parts.len(), each), keywords_say(values, ms));
    assert forall|q: Asked, f: Fate<Truth>| q.regex == dialect && #[trigger] a(q)(f) implies b(q)(
        f,
    ) by {
        let want = Seq::new(
            values.len(),
            |i: int|
                one_keyword(
                    q,
                    keywords_in(values, ms, i, i + 1),
                    has(ms, Modifier::Contains),
                    has(ms, Modifier::Cased),
                ),
        );
        assert(outcomes(q, parts.len(), each) =~= want);
    }
    lemma_comes_wider(r, dialect, a, b);
}

/// One predicate of all the keywords says what they do, where `all` is of one value or is not
/// there.
proof fn lemma_one_or_alone(r: Predicate, values: Seq<Value>, ms: Seq<Modifier>, dialect: Dialect)
    requires
        values.len() > 0,
        has(ms, Modifier::All) ==> values.len() == 1,
        comes(
            r,
            dialect,
            one_say(
                keywords_in(values, ms, 0, values.len() as int),
                has(ms, Modifier::Contains),
                has(ms, Modifier::Cased),
            ),
        ),
    ensures
        comes(r, dialect, keywords_say(values, ms)),
{
    let (contains, exact) = (has(ms, Modifier::Contains), has(ms, Modifier::Cased));
    let a = one_say(keywords_in(values, ms, 0, values.len() as int), contains, exact);
    let b = keywords_say(values, ms);
    assert forall|q: Asked, f: Fate<Truth>| q.regex == dialect && #[trigger] a(q)(f) implies b(q)(
        f,
    ) by {
        if has(ms, Modifier::All) {
            let want = Seq::new(
                values.len(),
                |i: int| one_keyword(q, keywords_in(values, ms, i, i + 1), contains, exact),
            );
            assert(want[0] == a(q));
            lemma_one_of(want, f);
        }
    }
    lemma_comes_wider(r, dialect, a, b);
}

} // verus!
