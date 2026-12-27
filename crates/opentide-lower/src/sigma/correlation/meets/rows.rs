//! What the rows at which the condition of a correlation holds are made of, and why they are
//! right: the predicates that compare the numbers, the rows a filter keeps, and how a number of
//! rules stands to a number.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::test::test;
use opentide_semantics::value::{Order, Record, Text, Value, key, keys, numbers, scaled, two_to};
use opentide_semantics::words::{Case, Elements, Quantor};
use opentide_sigma::rule::{Correlation, Scalar, Threshold, Value as Written, Word};
use vstd::prelude::*;

use super::super::super::correlated::{choice, compares, fields_of, is_compared, meets, meets_all};
use super::super::super::meaning::number_of;
use super::super::says::{
    can_compare, gives_firsts, gives_what_passes, has_firsts, has_what_passes, is_a_number,
    is_first_row, is_numbered, keeps, keeps_first, nth_column, passes, read_column, reading,
    readings, seen,
};
use super::super::{are_once, names_of};
use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::{
    Reads as _, compares as is_test, each, each_says, lemma_plain_options, lemma_test, lemma_usual,
    put_in, says, says_term,
};
use crate::told::exact::{
    May, comes_to, lemma_filter_comes, lemma_open_comes, lemma_settled, lemma_test_comes,
    lemma_wider, may_be, only, picked, settled, sifted,
};
use crate::told::{gives, lemma_all_tells, lemma_compared, lemma_plain_gives, worth};
use crate::words::Truth;

verus! {

/// The texts of some columns.
pub(super) open spec fn texts_of(of: Seq<String>) -> Seq<Text> {
    of.map_values(|name: String| name@)
}

/// Any outcome at all: what a part that is not taken may come to.
pub(super) open spec fn anything() -> May {
    |f: Fate<Truth>| true
}

/// Whether a predicate is true exactly when the value of a column meets a comparison, where that
/// value is a number or missing.
pub(super) open spec fn compared(of: Predicate, name: Text, c: (Word, Written)) -> bool {
    compared_to(of, name, c.0.text@, c.1.of)
}

/// The same of a comparison that the condition need not have.
pub(super) open spec fn compared_to(of: Predicate, name: Text, op: Text, than: Scalar) -> bool {
    forall|w: World, at: Scope|
        is_a_number(seen(at.row, name)) ==> #[trigger] may_be(
            w,
            of,
            at,
            settled(meets(seen(at.row, name), op, than)),
        )
}

/// Whether the columns of one reading have numbers.
pub(super) open spec fn all_numbers(row: Record, columns: Seq<Text>, end: Text) -> bool {
    forall|a: int| 0 <= a < columns.len() ==> is_a_number(seen(row, (#[trigger] columns[a]) + end))
}

/// Whether each of them meets the condition.
pub(super) open spec fn all_meet(
    row: Record,
    columns: Seq<Text>,
    end: Text,
    of: Threshold,
) -> bool {
    forall|a: int|
        0 <= a < columns.len() ==> meets_all(seen(row, (#[trigger] columns[a]) + end), of)
}

/// Whether a predicate is true exactly where each column of a reading meets the condition, at this
/// place, where those columns have numbers.
pub(super) open spec fn reads_at(
    w: World,
    r: Predicate,
    at: Scope,
    columns: Seq<Text>,
    end: Text,
    of: Threshold,
) -> bool {
    all_numbers(at.row, columns, end) ==> may_be(
        w,
        r,
        at,
        settled(all_meet(at.row, columns, end, of)),
    )
}

/// Whether it is so everywhere.
pub(super) open spec fn reads(r: Predicate, columns: Seq<Text>, end: Text, of: Threshold) -> bool {
    forall|w: World, at: Scope| #[trigger] reads_at(w, r, at, columns, end, of)
}

/// The columns of the reading that the product takes.
pub(super) open spec fn taken_columns(e: Env, counts: Seq<Vec<String>>) -> Seq<Text> {
    texts_of(counts[choice(e, "value_fields"@, counts.len())]@)
}

/// Whether a predicate reads the columns that the product takes so, everywhere.
pub(super) open spec fn reads_taken(
    r: Predicate,
    counts: Seq<Vec<String>>,
    end: Text,
    of: Threshold,
) -> bool {
    forall|w: World, at: Scope| #[trigger] reads_at(w, r, at, taken_columns(w.env, counts), end, of)
}

/// Whether each of some predicates is one comparison of one column, the one that `which` says,
/// and each comparison of each column is there.
pub(super) open spec fn asks_each(
    all: Seq<Predicate>,
    which: Seq<(int, int)>,
    columns: Seq<Text>,
    end: Text,
    of: Threshold,
) -> bool {
    &&& which.len() == all.len()
    &&& forall|i: int|
        0 <= i < all.len() ==> {
            let (a, b) = #[trigger] which[i];
            &&& 0 <= a < columns.len()
            &&& 0 <= b < of.compare@.len()
            &&& compared(all[i], columns[a] + end, of.compare@[b])
        }
    &&& forall|a: int, b: int|
        0 <= a < columns.len() && 0 <= b < of.compare@.len() ==> #[trigger] which.contains((a, b))
}

/// Whether each comparison that was asked holds for a row.
pub(super) open spec fn each_holds(
    row: Record,
    which: Seq<(int, int)>,
    columns: Seq<Text>,
    end: Text,
    of: Threshold,
) -> Seq<bool> {
    which.map_values(
        |p: (int, int)|
            meets(seen(row, columns[p.0] + end), of.compare@[p.1].0.text@, of.compare@[p.1].1.of),
    )
}

/// All that were asked hold exactly where each column meets the condition.
proof fn lemma_each_asked(
    row: Record,
    all: Seq<Predicate>,
    which: Seq<(int, int)>,
    columns: Seq<Text>,
    end: Text,
    of: Threshold,
)
    requires
        asks_each(all, which, columns, end, of),
    ensures
        ({
            let hold = each_holds(row, which, columns, end, of);
            (forall|i: int| 0 <= i < hold.len() ==> hold[i]) <==> all_meet(row, columns, end, of)
        }),
{
    let hold = each_holds(row, which, columns, end, of);
    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
        assert forall|a: int| 0 <= a < columns.len() implies meets_all(
            seen(row, (#[trigger] columns[a]) + end),
            of,
        ) by {
            assert forall|b: int| 0 <= b < of.compare@.len() implies meets(
                seen(row, columns[a] + end),
                (#[trigger] of.compare@[b]).0.text@,
                of.compare@[b].1.of,
            ) by {
                assert(which.contains((a, b)));
                let i = choose|i: int| 0 <= i < which.len() && which[i] == (a, b);
                assert(hold[i]);
            }
        }
    }
    if all_meet(row, columns, end, of) {
        assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
            let (a, b) = which[i];
            assert(meets_all(seen(row, columns[a] + end), of));
            assert(meets(seen(row, columns[a] + end), of.compare@[b].0.text@, of.compare@[b].1.of));
        }
    }
}

/// The one comparison, or `all` of them, is true exactly where each column meets the condition.
pub(super) proof fn lemma_one_reading(
    r: Predicate,
    all: Seq<Predicate>,
    which: Seq<(int, int)>,
    columns: Seq<Text>,
    end: Text,
    of: Threshold,
)
    requires
        asks_each(all, which, columns, end, of),
        (all.len() == 1 && r == all[0]) || forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(all, ps)),
    ensures
        reads(r, columns, end, of),
{
    assert forall|w: World, at: Scope| #[trigger] reads_at(w, r, at, columns, end, of) by {
        if all_numbers(at.row, columns, end) {
            let hold = each_holds(at.row, which, columns, end, of);
            lemma_each_asked(at.row, all, which, columns, end, of);
            assert forall|i: int| 0 <= i < all.len() implies may_be(
                w,
                #[trigger] all[i],
                at,
                settled(hold[i]),
            ) by {
                let (a, b) = which[i];
                assert(compared(all[i], columns[a] + end, of.compare@[b]));
                assert(is_a_number(seen(at.row, columns[a] + end)));
                assert(may_be(
                    w,
                    all[i],
                    at,
                    settled(
                        meets(
                            seen(at.row, columns[a] + end),
                            of.compare@[b].0.text@,
                            of.compare@[b].1.of,
                        ),
                    ),
                ));
            }
            if all.len() == 1 && r == all[0] {
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) <==> hold[0]);
                assert(may_be(w, all[0], at, settled(hold[0])));
            } else {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                    w,
                    p,
                    at,
                    settled(all_meet(at.row, columns, end, of)),
                ) by {
                    let ps = p->All_0;
                    assert forall|i: int| 0 <= i < ps.len() implies crate::told::tells(
                        w,
                        #[trigger] ps[i],
                        at,
                        hold[i],
                    ) by {
                        assert(says(all[i].formal(), ps[i]));
                        assert(may_be(w, all[i], at, settled(hold[i])));
                        lemma_settled(w, ps[i], at, hold[i]);
                    }
                    lemma_all_tells(w, ps, at, hold);
                    lemma_settled(w, p, at, all_meet(at.row, columns, end, of));
                }
            }
        }
    }
}

/// Anything is what a predicate comes to.
proof fn lemma_anything(w: World, p: means::Predicate, at: Scope)
    ensures
        comes_to(w, p, at, anything()),
{
    reveal(comes_to);
}

/// The readings, of which the product takes one, are true where each column of that one meets the
/// condition.
pub(super) proof fn lemma_readings(
    r: Predicate,
    made: Seq<Predicate>,
    counts: Seq<Vec<String>>,
    end: Text,
    of: Threshold,
    name: Text,
)
    requires
        made.len() == counts.len(),
        made.len() > 0,
        name == "sigma:"@ + "value_fields"@,
        forall|c: int|
            0 <= c < counts.len() ==> reads(#[trigger] made[c], texts_of(counts[c]@), end, of),
        (made.len() == 1 && r == made[0]) || forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(open) && open.id == name && (
            open.candidates matches Some(ps) && each_says(made, ps))),
    ensures
        reads_taken(r, counts, end, of),
{
    assert forall|w: World, at: Scope| #[trigger]
        reads_at(w, r, at, taken_columns(w.env, counts), end, of) by {
        let n = counts.len();
        let c = choice(w.env, "value_fields"@, n);
        let holds = all_meet(at.row, texts_of(counts[c]@), end, of);
        assert(taken_columns(w.env, counts) == texts_of(counts[c]@));
        if all_numbers(at.row, texts_of(counts[c]@), end) {
            assert(reads(made[c], texts_of(counts[c]@), end, of));
            assert(reads_at(w, made[c], at, texts_of(counts[c]@), end, of));
            assert(may_be(w, made[c], at, settled(holds)));
            if !(made.len() == 1 && r == made[0]) {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                    w,
                    p,
                    at,
                    settled(holds),
                ) by {
                    let open = p->Open_0;
                    let ps = open.candidates->0;
                    let may = Seq::new(
                        n,
                        |i: int|
                            if i == c {
                                settled(holds)
                            } else {
                                anything()
                            },
                    );
                    assert forall|i: int| 0 <= i < ps.len() implies comes_to(
                        w,
                        #[trigger] ps[i],
                        at,
                        may[i],
                    ) by {
                        assert(says(made[i].formal(), ps[i]));
                        if i != c {
                            lemma_anything(w, ps[i], at);
                        }
                    }
                    lemma_open_comes(w, open, at, may);
                    assert(picked(w.env, open.id, n) == c);
                }
            }
        }
    }
}

/// Of the two that the product's time frame chooses between, the one it takes tells what holds.
proof fn lemma_time_frame(
    w: World,
    at: Scope,
    open: means::Open<means::Predicate>,
    holds: bool,
    name: Text,
)
    requires
        name == "sigma:"@ + "time_frame"@,
        open.id == name,
        open.candidates matches Some(ps) && ps.len() == 2 && comes_to(
            w,
            ps[choice(w.env, "time_frame"@, 2)],
            at,
            settled(holds),
        ),
    ensures
        comes_to(w, means::Predicate::Open(open), at, settled(holds)),
{
    let ps = open.candidates->0;
    let c = choice(w.env, "time_frame"@, 2);
    let may = Seq::new(
        2,
        |i: int|
            if i == c {
                settled(holds)
            } else {
                anything()
            },
    );
    assert forall|i: int| 0 <= i < ps.len() implies comes_to(w, #[trigger] ps[i], at, may[i]) by {
        if i != c {
            lemma_anything(w, ps[i], at);
        }
    }
    lemma_open_comes(w, open, at, may);
    assert(picked(w.env, open.id, 2) == c);
}

/// Whether a word of a condition is read as this operator, negated or not.
pub(super) open spec fn read_as(word: Text, op: Op, negated: bool) -> bool {
    ||| word == "gt"@ && op is Gt && !negated
    ||| word == "gte"@ && op is Ge && !negated
    ||| word == "lt"@ && op is Lt && !negated
    ||| word == "lte"@ && op is Le && !negated
    ||| word == "eq"@ && (op matches Op::Eq(None)) && !negated
    ||| word == "neq"@ && (op matches Op::Eq(None)) && negated
}

/// The test of such an operator is true exactly when the number meets the comparison: a missing
/// one meets neither it nor its opposite.
proof fn lemma_verdict(
    w: World,
    t: means::Test,
    v: Value,
    word: Text,
    op: Op,
    negated: bool,
    than: Scalar,
)
    requires
        read_as(word, op, negated),
        crate::made::op_says(op, t.op),
        crate::made::case_says(op, t.case),
        t.matches == means::Choice::Set(Quantor::Any),
        t.elements == means::Choice::Set(Elements::Any),
        t.negated == means::Choice::Set(negated),
        t.convert is None,
        t.missing == means::Choice::Set(Truth::Unknown),
        t.both_missing == means::Choice::Set(Truth::Unknown),
        is_a_number(v),
        than is Int || than is Real,
    ensures
        test(w.env, w.module.tokenizers, t, v, seq![number_of(than)]) is True <==> meets(
            v,
            word,
            than,
        ),
{
    reveal_strlit("gt");
    reveal_strlit("gte");
    reveal_strlit("lt");
    reveal_strlit("lte");
    reveal_strlit("eq");
    reveal_strlit("neq");
    assert("gt"@.len() == 2 && "gte"@.len() == 3 && "lt"@.len() == 2 && "lte"@.len() == 3
        && "eq"@.len() == 2 && "neq"@.len() == 3);
    assert("gt"@[0] == 'g' && "lt"@[0] == 'l' && "eq"@[0] == 'e');
    assert("gte"@[0] == 'g' && "lte"@[0] == 'l' && "neq"@[0] == 'n');
    let n = number_of(than);
    let values = seq![n];
    let (e, own) = (w.env, w.module.tokenizers);
    reveal(test);
    lemma_compared(values);
    let against = opentide_semantics::test::compared_with(values, Elements::Any);
    assert(against =~= values);
    assert(against[0] == n);
    let each = against.map_values(|x: Value| opentide_semantics::test::compare(e, own, t, v, x));
    let one = opentide_semantics::test::compare(e, own, t, v, n);
    assert(each =~= seq![one]);
    assert(each[0] == one);
    assert(opentide_semantics::truth::any(each) == one) by {
        assert forall|x: Truth| each.contains(x) <==> x == one by {
            if x == one {
                assert(each.contains(each[0]));
            }
        }
    }
}

/// A test that was made of a column and a number, negated for `neq`, compares them so.
pub(super) proof fn lemma_compared_so(
    made: Predicate,
    first: formal::Json,
    field: Term,
    op: Op,
    values: Seq<Term>,
    negated: bool,
    column: Text,
    word: Text,
    than: Scalar,
)
    requires
        read_as(word, op, negated),
        is_test(first, field.formal(), op, each(values), Truth::Unknown.formal()),
        negated ==> put_in(first, "negated"@, formal::Json::Bool(true), made.formal()),
        !negated ==> made.formal() == first,
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field(column, None),
        values.len() == 1,
        than is Int || than is Real,
        forall|w: World, at: Scope| #[trigger] worth(w, values[0], at, number_of(than)),
    ensures
        compared_to(made, column, word, than),
{
    assert forall|w: World, at: Scope| is_a_number(seen(at.row, column)) implies #[trigger] may_be(
        w,
        made,
        at,
        settled(meets(seen(at.row, column), word, than)),
    ) by {
        let v = seen(at.row, column);
        let n = number_of(than);
        assert forall|p: means::Predicate| #[trigger] says(made.formal(), p) implies comes_to(
            w,
            p,
            at,
            settled(meets(v, word, than)),
        ) by {
            Truth::Unknown.lemma_reads();
            if negated {
                reveal_strlit("negated");
                reveal_strlit("match");
                reveal_strlit("as");
                reveal_strlit("elements");
                reveal_strlit("both_missing");
                lemma_plain_options(
                    first,
                    field.formal(),
                    op,
                    each(values),
                    Truth::Unknown.formal(),
                );
                lemma_test(
                    first,
                    made.formal(),
                    field.formal(),
                    op,
                    each(values),
                    Truth::Unknown.formal(),
                    p,
                );
                opentide_semantics::alike::lemma_word(true, formal::Json::Bool(true));
            } else {
                lemma_usual(first, field.formal(), op, each(values), Truth::Unknown.formal(), p);
            }
            let t = p->Test_0;
            assert(t.negated == means::Choice::Set(negated));
            assert(t.matches == means::Choice::Set(Quantor::Any));
            assert(t.elements == means::Choice::Set(Elements::Any));
            assert(t.convert is None);
            assert(t.both_missing == t.missing);
            lemma_plain_gives(w, t.test, at, v);
            let all = each(values)->List_0;
            assert(all[0] == values[0].formal());
            assert(says_term(all[0], t.values[0]));
            assert(worth(w, values[0], at, n));
            let worths = seq![n];
            assert forall|i: int| 0 <= i < worths.len() implies gives(
                w,
                #[trigger] t.values[i],
                at,
                worths[i],
            ) by {}
            lemma_test_comes(w, t, at, v, worths);
            lemma_verdict(w, t, v, word, op, negated, than);
            lemma_wider(
                w,
                p,
                at,
                only(test(w.env, w.module.tokenizers, t, v, worths)),
                settled(meets(v, word, than)),
            );
        }
    }
}

/// Whether a comparison is one with a number that a condition may make.
pub(super) open spec fn is_one(c: (Word, Written)) -> bool {
    compares(c.0.text@) && !(number_of(c.1.of) is Missing)
}

/// The rows that a filter keeps, by their places.
pub(super) open spec fn kept_places(n: nat, keep: spec_fn(int) -> bool) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else if keep(n - 1) {
        kept_places((n - 1) as nat, keep).push(n - 1)
    } else {
        kept_places((n - 1) as nat, keep)
    }
}

/// A filter whose predicate is true exactly for the rows to keep gives those, each once.
proof fn lemma_sifted_keeps(rows: Table, said: Seq<Fate<Truth>>, keep: spec_fn(int) -> bool)
    requires
        said.len() == rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> (#[trigger] said[k] matches Ok(t) && (t is True <==> keep(k))),
    ensures
        ({
            let kept = kept_places(rows.len(), keep);
            &&& sifted(rows, said) == Ok::<Table, Stop>(kept.map_values(|i: int| rows[i]))
            &&& kept.no_duplicates()
            &&& forall|i: int| #[trigger] kept.contains(i) <==> 0 <= i < rows.len() && keep(i)
        }),
    decreases rows.len(),
{
    let kept = kept_places(rows.len(), keep);
    if rows.len() == 0 {
        assert(kept.map_values(|i: int| rows[i]) =~= Seq::empty());
    } else {
        let n = rows.len() - 1;
        let (before, saying) = (rows.drop_last(), said.drop_last());
        assert forall|k: int| 0 <= k < before.len() implies (#[trigger] saying[k] matches Ok(t) && (
        t is True <==> keep(k))) by {
            assert(saying[k] == said[k]);
        }
        lemma_sifted_keeps(before, saying, keep);
        let done = kept_places(n as nat, keep);
        assert(said.last() == said[n]);
        assert forall|i: int| 0 <= i < done.len() implies 0 <= #[trigger] done[i] < n by {
            assert(done.contains(done[i]));
        }
        assert(done.map_values(|i: int| before[i]) =~= done.map_values(|i: int| rows[i]));
        if keep(n) {
            assert(kept =~= done.push(n));
            assert(kept.map_values(|i: int| rows[i]) =~= done.map_values(|i: int| rows[i]).push(
                rows.last(),
            ));
            assert forall|i: int| #[trigger]
                kept.contains(i) <==> 0 <= i < rows.len() && keep(i) by {
                if done.contains(i) {
                    let j = choose|j: int| 0 <= j < done.len() && done[j] == i;
                    assert(kept[j] == i);
                }
                if i == n {
                    assert(kept[done.len() as int] == n);
                }
            }
        } else {
            assert(kept == done);
        }
    }
}

/// A filter whose predicate is true where the numbers of a row meet the condition keeps those.
pub(super) proof fn lemma_what_passes(
    of: Threshold,
    correlation: Correlation,
    q: means::Plan,
    p: means::Plan,
    names: Seq<Seq<Text>>,
)
    requires
        p matches means::Plan::Filter { input, condition } && *input == q && forall|
            w: World,
            here: Scope,
        |
            can_compare(w.env, correlation, here.row, names) ==> #[trigger] comes_to(
                w,
                condition,
                here,
                settled(passes(w.env, correlation, here.row, names)),
            ),
    ensures
        gives_what_passes(correlation, q, p, names),
{
    let condition = p->Filter_condition;
    assert forall|w: World, at: Scope|
        has_what_passes(correlation, w, q, #[trigger] table(w, p, at), names) by {
        let may = |row: Record|
            if can_compare(w.env, correlation, row, names) {
                settled(passes(w.env, correlation, row, names))
            } else {
                anything()
            };
        assert forall|here: Scope| #[trigger] comes_to(w, condition, here, may(here.row)) by {
            if can_compare(w.env, correlation, here.row, names) {
                assert(comes_to(
                    w,
                    condition,
                    here,
                    settled(passes(w.env, correlation, here.row, names)),
                ));
            } else {
                lemma_anything(w, condition, here);
            }
        }
        lemma_filter_comes(w, p, at, may);
        let below = at.part(0);
        match table(w, q, below) {
            Err(stop) => {
                assert(table(w, p, at) == Err::<Table, Stop>(stop));
                assert(has_what_passes(correlation, w, q, table(w, p, at), names));
            },
            Ok(rows) => {
                if forall|i: int|
                    0 <= i < rows.len() ==> can_compare(
                        w.env,
                        correlation,
                        (#[trigger] rows[i]).row,
                        names,
                    ) {
                    let said = crate::told::exact::heard(w, condition, at.part(9), rows);
                    let keep = |i: int| passes(w.env, correlation, rows[i].row, names);
                    assert forall|k: int| 0 <= k < rows.len() implies (
                    #[trigger] said[k] matches Ok(t) && (t is True <==> keep(k))) by {
                        assert(can_compare(w.env, correlation, rows[k].row, names));
                        assert(may(rows[k].row)(said[k]));
                    }
                    lemma_sifted_keeps(rows, said, keep);
                    let kept = kept_places(rows.len(), keep);
                    let out = kept.map_values(|i: int| rows[i]);
                    assert(table(w, p, at) == Ok::<Table, Stop>(out));
                    assert forall|i: int| #[trigger]
                        kept.contains(i) <==> 0 <= i < rows.len() && passes(
                            w.env,
                            correlation,
                            rows[i].row,
                            names,
                        ) by {
                        assert(kept.contains(i) <==> 0 <= i < rows.len() && keep(i));
                    }
                    assert(keeps(w.env, correlation, rows, out, kept, names));
                    let made = table(w, p, at);
                    assert(made matches Ok(got) && got == out);
                    assert(exists|some: Seq<int>| #[trigger]
                        keeps(w.env, correlation, rows, made->Ok_0, some, names));
                    assert(has_what_passes(correlation, w, q, table(w, p, at), names));
                } else {
                    assert(has_what_passes(correlation, w, q, table(w, p, at), names));
                }
            },
        }
    }
}

/// The number of an element is the first one's where it equals 0.
proof fn lemma_is_zero(n: int)
    ensures
        meets(Value::Int(n), "eq"@, Scalar::Int(0)) <==> n == 0,
{
    reveal_strlit("gt");
    reveal_strlit("gte");
    reveal_strlit("lt");
    reveal_strlit("lte");
    reveal_strlit("eq");
    assert("gt"@.len() == 2 && "gte"@.len() == 3 && "lt"@.len() == 2 && "lte"@.len() == 3
        && "eq"@.len() == 2);
    assert("gt"@[0] == 'g' && "lt"@[0] == 'l' && "eq"@[0] == 'e');
    reveal_with_fuel(key, 2);
    reveal(keys);
    lemma_powers(1074, 0);
    let unit = two_to(1074);
    assert(n * unit == 0 <==> n == 0) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(0 * unit == 0);
}

/// One such test tells whether the number of its field is 0.
proof fn lemma_first_test(
    test: Predicate,
    name: Text,
    said: means::Predicate,
    w: World,
    here: Scope,
)
    requires
        compared_to(test, name, "eq"@, Scalar::Int(0)),
        says(test.formal(), said),
        seen(here.row, name) is Int,
    ensures
        crate::told::tells(w, said, here, seen(here.row, name) == Value::Int(0)),
{
    let v = seen(here.row, name);
    lemma_is_zero(v->Int_0);
    assert(is_a_number(v));
    assert(may_be(w, test, here, settled(meets(v, "eq"@, Scalar::Int(0)))));
    lemma_settled(w, said, here, v == Value::Int(0));
}

/// The numbers of the fields, each once, are all 0 exactly in a row of the first element.
proof fn lemma_first_fields(of: Correlation, fields: Seq<&Word>, row: Record)
    requires
        are_once(fields, fields_of(of)),
    ensures
        (forall|i: int|
            0 <= i < fields.len() ==> seen(row, nth_column((#[trigger] fields[i]).text@))
                == Value::Int(0)) <==> is_first_row(of, row),
{
    if forall|i: int|
        0 <= i < fields.len() ==> seen(row, nth_column((#[trigger] fields[i]).text@)) == Value::Int(
            0,
        ) {
        assert forall|k: int| 0 <= k < fields_of(of).len() implies seen(
            row,
            nth_column((#[trigger] fields_of(of)[k]).text@),
        ) == Value::Int(0) by {
            let i = choose|i: int|
                0 <= i < fields.len() && (#[trigger] fields[i]).text@ == fields_of(of)[k].text@;
            assert(seen(row, nth_column(fields[i].text@)) == Value::Int(0));
        }
    }
    if is_first_row(of, row) {
        assert forall|i: int| 0 <= i < fields.len() implies seen(
            row,
            nth_column((#[trigger] fields[i]).text@),
        ) == Value::Int(0) by {
            assert(fields_of(of).contains(*fields[i]));
            let k = choose|k: int| 0 <= k < fields_of(of).len() && fields_of(of)[k] == *fields[i];
            assert(seen(row, nth_column(fields_of(of)[k].text@)) == Value::Int(0));
        }
    }
}

/// `all` of the tests is true exactly for a row of the first element of each field.
proof fn lemma_first_tests(
    of: Correlation,
    fields: Seq<&Word>,
    tests: Seq<Predicate>,
    condition: means::Predicate,
    w: World,
    here: Scope,
)
    requires
        are_once(fields, fields_of(of)),
        tests.len() == fields.len(),
        forall|i: int|
            0 <= i < tests.len() ==> compared_to(
                #[trigger] tests[i],
                nth_column(fields[i].text@),
                "eq"@,
                Scalar::Int(0),
            ),
        condition matches means::Predicate::All(ps) && each_says(tests, ps),
        is_numbered(of, here.row),
    ensures
        comes_to(w, condition, here, settled(is_first_row(of, here.row))),
{
    let ps = condition->All_0;
    let hold = Seq::new(
        fields.len(),
        |i: int| seen(here.row, nth_column(fields[i].text@)) == Value::Int(0),
    );
    assert forall|i: int| 0 <= i < ps.len() implies crate::told::tells(
        w,
        #[trigger] ps[i],
        here,
        hold[i],
    ) by {
        let name = nth_column(fields[i].text@);
        assert(fields_of(of).contains(*fields[i]));
        let k = choose|k: int| 0 <= k < fields_of(of).len() && fields_of(of)[k] == *fields[i];
        assert(seen(here.row, nth_column(fields_of(of)[k].text@)) is Int);
        assert(compared_to(tests[i], name, "eq"@, Scalar::Int(0)));
        assert(says(tests[i].formal(), ps[i]));
        lemma_first_test(tests[i], name, ps[i], w, here);
    }
    lemma_all_tells(w, ps, here, hold);
    lemma_first_fields(of, fields, here.row);
    assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) <==> is_first_row(of, here.row)) by {
        if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
            assert forall|i: int| 0 <= i < fields.len() implies seen(
                here.row,
                nth_column((#[trigger] fields[i]).text@),
            ) == Value::Int(0) by {
                assert(hold[i]);
            }
        }
    }
    lemma_settled(w, condition, here, is_first_row(of, here.row));
}

/// A filter with these tests keeps the rows of the first element.
pub(super) proof fn lemma_firsts(
    of: Correlation,
    fields: Seq<&Word>,
    tests: Seq<Predicate>,
    q: means::Plan,
    p: means::Plan,
)
    requires
        are_once(fields, fields_of(of)),
        tests.len() == fields.len(),
        forall|i: int|
            0 <= i < tests.len() ==> compared_to(
                #[trigger] tests[i],
                nth_column(fields[i].text@),
                "eq"@,
                Scalar::Int(0),
            ),
        p matches means::Plan::Filter { input, condition } && *input == q && (
        condition matches means::Predicate::All(ps) && each_says(tests, ps)),
    ensures
        gives_firsts(of, q, p),
{
    let condition = p->Filter_condition;
    assert forall|w: World, at: Scope| has_firsts(of, w, q, #[trigger] table(w, p, at)) by {
        let may = |row: Record|
            if is_numbered(of, row) {
                settled(is_first_row(of, row))
            } else {
                anything()
            };
        assert forall|here: Scope| #[trigger] comes_to(w, condition, here, may(here.row)) by {
            if is_numbered(of, here.row) {
                lemma_first_tests(of, fields, tests, condition, w, here);
            } else {
                lemma_anything(w, condition, here);
            }
        }
        lemma_filter_comes(w, p, at, may);
        let below = at.part(0);
        if let Err(stop) = table(w, q, below) {
            assert(table(w, p, at) == Err::<Table, Stop>(stop));
        }
        if let Ok(rows) = table(w, q, below) {
            if forall|i: int| 0 <= i < rows.len() ==> is_numbered(of, (#[trigger] rows[i]).row) {
                let said = crate::told::exact::heard(w, condition, at.part(9), rows);
                let keep = |i: int| is_first_row(of, rows[i].row);
                assert forall|k: int| 0 <= k < rows.len() implies (#[trigger] said[k] matches Ok(t)
                    && (t is True <==> keep(k))) by {
                    assert(is_numbered(of, rows[k].row));
                    assert(may(rows[k].row)(said[k]));
                }
                lemma_sifted_keeps(rows, said, keep);
                let kept = kept_places(rows.len(), keep);
                let out = kept.map_values(|i: int| rows[i]);
                assert(table(w, p, at) == Ok::<Table, Stop>(out));
                assert forall|i: int| #[trigger] kept.contains(i) <==> 0 <= i < rows.len()
                    && is_first_row(of, rows[i].row) by {
                    assert(kept.contains(i) <==> 0 <= i < rows.len() && keep(i));
                }
                assert(keeps_first(of, rows, out, kept));
                let made = table(w, p, at);
                assert(made matches Ok(got) && got == out);
                assert(exists|some: Seq<int>| #[trigger]
                    keeps_first(of, rows, made->Ok_0, some));
            }
        }
        assert(table(w, q, below) == table(w, q, below));
        assert(has_firsts(of, w, q, table(w, p, at)));
    }
}

/// The predicate that the columns are read with is true where the numbers of a row meet the
/// condition: with the columns as they are, or those of a grid, as the product's time frame is.
pub(super) proof fn lemma_condition(
    condition: means::Predicate,
    plain: Predicate,
    fixed: Predicate,
    open: means::Open<means::Predicate>,
    correlation: Correlation,
    of: Threshold,
    counts: Seq<Vec<String>>,
    name: Text,
)
    requires
        correlation.condition == Some(of),
        counts.len() == readings(correlation),
        name == "sigma:"@ + "time_frame"@,
        condition == means::Predicate::Open(open),
        open.id == name,
        open.candidates matches Some(ps) && ps.len() == 2 && says(plain.formal(), ps[0]) && says(
            fixed.formal(),
            ps[1],
        ),
        reads_taken(plain, counts, ""@, of),
        reads_taken(fixed, counts, "::fixed"@, of),
    ensures
        forall|w: World, here: Scope|
            can_compare(w.env, correlation, here.row, names_of(counts)) ==> #[trigger] comes_to(
                w,
                condition,
                here,
                settled(passes(w.env, correlation, here.row, names_of(counts))),
            ),
{
    let names = names_of(counts);
    assert forall|w: World, here: Scope|
        can_compare(w.env, correlation, here.row, names) implies #[trigger] comes_to(
        w,
        condition,
        here,
        settled(passes(w.env, correlation, here.row, names)),
    ) by {
        let c = choice(w.env, "value_fields"@, counts.len());
        assert(c == reading(w.env, correlation));
        let columns = texts_of(counts[c]@);
        assert(names[c] =~= columns);
        let grid = choice(w.env, "time_frame"@, 2);
        let end = if grid == 1 {
            "::fixed"@
        } else {
            ""@
        };
        reveal_strlit("");
        assert forall|a: int| 0 <= a < columns.len() implies read_column(
            w.env,
            #[trigger] columns[a],
        ) == columns[a] + end by {
            if grid != 1 {
                assert(columns[a] + ""@ =~= columns[a]);
            }
        }
        let holds = passes(w.env, correlation, here.row, names);
        assert(all_numbers(here.row, columns, end)) by {
            assert forall|a: int| 0 <= a < columns.len() implies is_a_number(
                seen(here.row, (#[trigger] columns[a]) + end),
            ) by {
                assert(is_a_number(seen(here.row, read_column(w.env, names[c][a]))));
            }
        }
        assert(holds <==> all_meet(here.row, columns, end, of)) by {
            if holds {
                assert forall|a: int| 0 <= a < columns.len() implies meets_all(
                    seen(here.row, (#[trigger] columns[a]) + end),
                    of,
                ) by {
                    assert(meets_all(seen(here.row, read_column(w.env, names[c][a])), of));
                }
            }
            if all_meet(here.row, columns, end, of) {
                assert forall|k: int| 0 <= k < names[c].len() implies meets_all(
                    seen(here.row, read_column(w.env, #[trigger] names[c][k])),
                    of,
                ) by {
                    assert(meets_all(seen(here.row, columns[k] + end), of));
                }
            }
        }
        let ps = open.candidates->0;
        if grid == 1 {
            assert(taken_columns(w.env, counts) == columns);
            assert(reads_at(w, fixed, here, columns, "::fixed"@, of));
            assert(may_be(w, fixed, here, settled(all_meet(here.row, columns, end, of))));
            assert(comes_to(w, ps[1], here, settled(holds)));
        } else {
            assert(taken_columns(w.env, counts) == columns);
            assert(reads_at(w, plain, here, columns, ""@, of));
            assert(may_be(w, plain, here, settled(all_meet(here.row, columns, end, of))));
            assert(comes_to(w, ps[0], here, settled(holds)));
        }
        lemma_time_frame(w, here, open, holds, name);
    }
}

/// Whether a number of rules meets one comparison.
pub(super) open spec fn count_meets(count: int, c: (Word, Written)) -> bool {
    is_one(c) && meets(Value::Int(count), c.0.text@, c.1.of)
}

/// Each comparison is met exactly when the condition is one of numbers and the count meets it.
pub(super) proof fn lemma_count_meets(condition: Threshold, count: int)
    requires
        condition.compare@.len() > 0,
    ensures
        (forall|i: int|
            0 <= i < condition.compare@.len() ==> count_meets(
                count,
                #[trigger] condition.compare@[i],
            )) <==> is_compared(condition) && meets_all(Value::Int(count), condition),
{
}

/// The powers of 2 multiply.
pub(super) proof fn lemma_powers(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
        two_to(a) > 0,
    decreases a,
{
    if a == 0 {
        assert(two_to(0) == 1);
    } else {
        lemma_powers((a - 1) as nat, b);
        let (x, y) = (two_to((a - 1) as nat), two_to(b));
        assert(two_to(a) == 2 * x);
        assert(two_to(a + b) == 2 * two_to((a - 1 + b) as nat));
        assert(2 * (x * y) == (2 * x) * y) by (nonlinear_arith);
    }
}

/// A greater power is greater.
proof fn lemma_greater(a: nat, b: nat)
    requires
        a <= b,
    ensures
        two_to(a) <= two_to(b),
{
    lemma_powers(a, (b - a) as nat);
    lemma_powers((b - a) as nat, 0);
    let (x, y) = (two_to(a), two_to((b - a) as nat));
    assert(x <= x * y) by (nonlinear_arith)
        requires
            x >= 0,
            y >= 1,
    ;
}

/// A double above the greatest `i64` has a whole half, which is a double too: by these a number of
/// rules beyond that stands to it exactly.
pub(super) proof fn lemma_halved(bits: u64, count: u64)
    requires
        scaled(bits) > i64::MAX * two_to(1074),
        count > i64::MAX,
    ensures
        bits >= 0x10_0000_0000_0000,
        ({
            let half = scaled((bits - 0x10_0000_0000_0000) as u64);
            let halves = numbers((count / 2) * two_to(1074), half);
            numbers(count * two_to(1074), scaled(bits)) == if halves is Tied && count % 2 == 1 {
                Order::After
            } else {
                halves
            }
        }),
{
    assert(two_to(52) == 0x10_0000_0000_0000nat) by (compute_only);
    assert(two_to(53) == 0x20_0000_0000_0000nat) by (compute_only);
    assert(two_to(62) == 0x4000_0000_0000_0000nat) by (compute_only);
    assert(two_to(63) == 0x8000_0000_0000_0000nat) by (compute_only);
    let unit = two_to(1074);
    lemma_powers(1074, 0);
    assert(i64::MAX * unit >= 0) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    let sign = bits as nat / two_to(63);
    let power = bits as nat / two_to(52) % 2048;
    let digits = bits as nat % two_to(52);
    let size: nat = if power == 0 {
        digits
    } else {
        (two_to(52) + digits) * two_to((power - 1) as nat)
    };
    assert(sign == 0);
    assert(scaled(bits) == size);
    // A power this low makes a size below the greatest `i64`.
    assert(power > 1084) by {
        if power <= 1084 {
            lemma_powers(62, 1074);
            assert(two_to(1136) == two_to(62) * unit);
            assert(i64::MAX * unit >= two_to(62) * unit) by (nonlinear_arith)
                requires
                    unit > 0,
                    two_to(62) <= i64::MAX,
            ;
            let below: nat = if power == 0 {
                0
            } else {
                (power - 1) as nat
            };
            lemma_powers(53, below);
            lemma_powers(below, 0);
            assert(size < two_to(53) * two_to(below)) by {
                let y = two_to(below);
                if power == 0 {
                    assert(two_to(53) * y >= two_to(53)) by (nonlinear_arith)
                        requires
                            y >= 1,
                    ;
                } else {
                    let x = two_to(52) + digits;
                    assert(x * y < two_to(53) * y) by (nonlinear_arith)
                        requires
                            x < two_to(53),
                            y >= 1,
                    ;
                }
            }
            lemma_greater(53 + below, 1136);
        }
    }
    assert(bits as int / 0x10_0000_0000_0000 >= power);
    let half = (bits - 0x10_0000_0000_0000) as u64;
    assert(half as nat / two_to(63) == 0);
    assert(half as nat / two_to(52) == bits as nat / two_to(52) - 1);
    assert(half as nat % two_to(52) == digits);
    assert(half as nat / two_to(52) % 2048 == power - 1);
    let x = two_to(52) + digits;
    let y = two_to((power - 2) as nat);
    assert(two_to((power - 1) as nat) == 2 * y);
    assert(scaled(half) == x * y);
    assert(scaled(bits) == 2 * scaled(half)) by (nonlinear_arith)
        requires
            scaled(bits) == x * (2 * y),
            scaled(half) == x * y,
    ;
    // And the half is a whole number.
    lemma_powers((power - 2 - 1074) as nat, 1074);
    let z = two_to((power - 2 - 1074) as nat);
    let m = x * z;
    assert(scaled(half) == m * unit) by (nonlinear_arith)
        requires
            scaled(half) == x * y,
            y == z * unit,
            m == x * z,
    ;
    let q = count / 2;
    let r = count % 2;
    assert(count * unit == 2 * (q * unit) + r * unit) by (nonlinear_arith)
        requires
            count == 2 * q + r,
    ;
    assert(r * unit == if r == 0 {
        0
    } else {
        unit
    }) by (nonlinear_arith)
        requires
            0 <= r < 2,
    ;
    assert(scaled(bits) == 2 * (m * unit));
    if q < m {
        assert(q * unit + unit <= m * unit) by (nonlinear_arith)
            requires
                q + 1 <= m,
                unit > 0,
        ;
    } else if q > m {
        assert(q * unit >= m * unit + unit) by (nonlinear_arith)
            requires
                q >= m + 1,
                unit > 0,
        ;
    } else {
        assert(q * unit == m * unit);
    }
}

} // verus!
