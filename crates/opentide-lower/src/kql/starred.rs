//! The proof of a search of the whole row, `* has "x"` and its like (#5243).
//!
//! A module's row is every text in every field whose name does not start with `$`, and
//! KQL's `*` is every column. The two are the same only where a row has no field but the
//! columns, each holding what its type holds ([`of_plain`]): a table in Kusto has no
//! other. A word of ASCII that reads as no number is in no column but a `string` one,
//! so the claim is made of such rows and such a word alone.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_of, taken};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::number::is_finite;
use opentide_semantics::test::{compare, compared_with, lemma_compared_plain, on_texts, test};
use opentide_semantics::text::{contains, ends, fold, has_word, starts};
use opentide_semantics::truth::{Truth as Said, any, not};
use opentide_semantics::value::{
    Record, Text, Value, below, column, in_order, leaves, leaves_under, one, own, place, texts,
};
use opentide_semantics::words::{Case as MeansCase, Word as _};
use vstd::prelude::*;
use vstd::utf8::is_ascii_chars;

use super::compared::lemma_yes;
use super::frame::{covered, holds, lemma_no_relation, searches_row};
use super::meaning::tables::at_row;
use super::meaning::texts::{
    Looked, can_have, held, number_searched, on_text as on_text_may, star, star_column,
    text_operator, text_test,
};
use super::meaning::values::{asks, converted as value_converted};
use super::meaning::{Asked, kept_as, read};
use super::meaning::{Tabled, constant, type_of, value};
use super::searched::{
    begins_with, lemma_drawn_one, lemma_text_close, means_of, text_shape, texts_only,
};
use super::staged::{all_fit, covers_where};
use super::tree::{Expr, Says};
use super::types::Type;
use crate::form::{Constant, Op, Predicate, Term, Value as _};
use crate::made::{
    Reads as _, compares, each as each_said, lemma_plain_options, lemma_test, put_in, says,
    says_term,
};
use crate::told::exact::{May, any_of, drawn, joined_any, may_be, not_of, turned};
use crate::told::outcomes::drafts::{lemma_test_may_be, lemma_wider_may_be, reads_test};
use crate::told::outcomes::{self, Comes, compared, just, tried, worth_any};
use crate::words::{Elements, Truth};

verus! {

// ------------------------------------------------------------------ the claim
/// Whether a name is what a column of the query is kept as.
pub(in crate::kql) open spec fn is_column(q: Asked, name: Text) -> bool {
    exists|k: int|
        0 <= k < q.columns.len() && kept_as(q.stored, (#[trigger] q.columns[k]).0) == name
}

/// Whether a field is what a column of a type holds in a table. A `guid` is held as a
/// text, which the module searches and Kusto does not, and a `dynamic` column is searched
/// otherwise than a text (#6056): neither is covered. Nor is a `real` that is no number:
/// Kusto finds `real(+inf)` by `inf`.
pub(in crate::kql) open spec fn field_fits(ty: Type, v: Value) -> bool {
    match ty {
        Type::Str => v is Str || v is Missing,
        Type::Int | Type::Long => v is Int || v is Missing,
        Type::Real => v is Missing || (v matches Value::Real(x) && is_finite(x)),
        Type::Bool => v is Bool || v is Missing,
        Type::Time => v is Time || v is Missing,
        Type::Span => v is Duration || v is Missing,
        Type::Guid | Type::Dyn | Type::Unknown => false,
    }
}

/// Whether a column's type is one that a search is covered of.
pub(in crate::kql) open spec fn is_searched_type(ty: Type) -> bool {
    !(ty is Guid || ty is Dyn || ty is Unknown)
}

/// Whether the row of a table has no field but its columns', each what the column holds.
/// A field whose name starts with one `$` is the module's own, which no search sees.
///
/// The proof doesn't need the first: of an open row the meaning says nothing, which is not to
/// count as covered.
pub(in crate::kql) open spec fn of_plain(q: Asked) -> bool {
    &&& !q.open
    &&& in_order(q.row)
    &&& forall|k: int|
        0 <= k < q.columns.len() ==> is_searched_type((#[trigger] q.columns[k]).1) && !own(
            kept_as(q.stored, q.columns[k].0),
        )
    &&& forall|i: int|
        0 <= i < q.row.len() && !own((#[trigger] q.row[i]).0) ==> is_column(q, q.row[i].0)
    &&& forall|i: int, k: int|
        #![trigger q.row[i], q.columns[k]]
        0 <= i < q.row.len() && 0 <= k < q.columns.len() && q.row[i].0 == kept_as(
            q.stored,
            q.columns[k].0,
        ) ==> field_fits(q.columns[k].1, q.row[i].1)
}

/// Whether a value is no list and no map.
spec fn scalar(v: Value) -> bool {
    !(v is List || v is Map)
}

/// Whether a term is the module's row.
pub(in crate::kql) open spec fn is_row(t: Term) -> bool {
    &&& get(t.formal(), "row"@) is Some
    &&& forall|x: means::Term| #[trigger] says_term(t.formal(), x) ==> x == means::Term::Row
}

/// Whether a way to look is one of `contains`, `startswith`, `endswith`, `has`, `hasprefix`
/// and `hassuffix`.
pub(in crate::kql) open spec fn is_plain_look(looked: Looked) -> bool {
    match looked {
        Looked::Contains | Looked::Starts | Looked::Ends => true,
        Looked::Word(part) => part is Whole || part is Prefix || part is Suffix,
        Looked::Equal => false,
    }
}

/// Whether a table has a column of texts. Kusto finds no row of one that has none by
/// `* !has "word"`, though `not(* has "word")` is true of each, and refuses a `search` of it
/// (measured: Kusto emulator, 2027-01-01).
pub(in crate::kql) open spec fn has_texts(columns: Seq<(Text, Type)>) -> bool {
    exists|k: int| 0 <= k < columns.len() && (#[trigger] columns[k]).1 is Str
}

/// Whether the module's row has a column, with no more and no less than a search finds in it: of
/// a searched type, and with a name that does not begin with `$`, as the module's own do. One of
/// the query's that does (`$table`) is looked through by its name.
pub(in crate::kql) open spec fn is_told(name: Text, ty: Type) -> bool {
    is_searched_type(ty) && !begins_with(name, "$"@)
}

/// Whether the lowering tests the whole row for a search of it, rather than each column: every
/// column is known, the module's row has each, and one is of texts.
pub(in crate::kql) open spec fn is_told_row(columns: Seq<(Text, Type)>, open: bool) -> bool {
    &&& !open
    &&& has_texts(columns)
    &&& forall|k: int| 0 <= k < columns.len() ==> is_told((#[trigger] columns[k]).0, columns[k].1)
}

/// Whether a search of the row for this is covered: by a string operator, of a text of ASCII
/// that is not empty and that the module reads as no number. One with a `,` is out: Kusto finds
/// a `real` 100000 by "100,000".
pub(in crate::kql) open spec fn is_word(op: Text, s: Text) -> bool {
    &&& text_operator(op) matches Some((looked, cs, negated)) && is_plain_look(looked)
    &&& s.len() > 0
    &&& is_ascii_chars(s)
    &&& !s.contains(',')
    &&& number_searched(s) is None
}

// ------------------------------------------------------------------ what the module tests
/// What a test of a row gives when nothing is there to compare.
pub(in crate::kql) open spec fn gives_missing(negated: bool) -> Truth {
    if negated {
        Truth::True
    } else {
        Truth::False
    }
}

/// What the row test is made of: the test, of any element, and negated for a `!`.
pub(in crate::kql) open spec fn row_shaped(
    row: Term,
    op: Op,
    values: Seq<Term>,
    negated: bool,
    r: formal::Json,
) -> bool {
    exists|first: formal::Json, second: formal::Json|
        {
            &&& #[trigger] compares(
                first,
                row.formal(),
                op,
                each_said(values),
                gives_missing(negated).formal(),
            )
            &&& #[trigger] put_in(first, "elements"@, Elements::Any.formal(), second)
            &&& if negated {
                put_in(second, "negated"@, formal::Json::Bool(true), r)
            } else {
                r == second
            }
        }
}

/// A test comes to what the definition says of it, of the row and of one value.
proof fn lemma_row_sides(
    w: World,
    r: Predicate,
    row: Term,
    y: Term,
    shaped_as: formal::Json,
    op: Op,
    how: means::Op,
    case: MeansCase,
    negated: bool,
    at: Scope,
    a: Comes,
    b: Comes,
)
    requires
        row_shaped(row, op, seq![y], negated, shaped_as),
        crate::made::dressed(r.formal(), shaped_as),
        how == means_of(op),
        match op {
            Op::Contains(of) | Op::Prefix(of) | Op::Suffix(of) => of.formal() == case.formal(),
            Op::Word(of, tokenizer, _) => of.formal() == case.formal() && tokenizer.formal()
                == formal::Json::Str("letters_digits"@),
            _ => false,
        },
        worth_any(w, row, at, a),
        worth_any(w, y, at, b),
    ensures
        may_be(
            w,
            r,
            at,
            tried(
                w.env,
                w.module.tokenizers,
                text_shape(
                    how,
                    case,
                    if negated {
                        Truth::True
                    } else {
                        Truth::False
                    },
                    negated,
                ),
                a,
                seq![b],
            ),
        ),
{
    let missing = if negated {
        Truth::True
    } else {
        Truth::False
    };
    let shaped = text_shape(how, case, missing, negated);
    assert(missing == gives_missing(negated));
    let (first, second) = choose|first: formal::Json, second: formal::Json|
        {
            &&& #[trigger] compares(
                first,
                row.formal(),
                op,
                each_said(seq![y]),
                gives_missing(negated).formal(),
            )
            &&& #[trigger] put_in(first, "elements"@, Elements::Any.formal(), second)
            &&& if negated {
                put_in(second, "negated"@, formal::Json::Bool(true), shaped_as)
            } else {
                shaped_as == second
            }
        };
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies reads_test(
        p,
        row,
        seq![y],
        shaped,
    ) by {
        reveal_strlit("match");
        reveal_strlit("as");
        reveal_strlit("elements");
        reveal_strlit("negated");
        reveal_strlit("both_missing");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        reveal_strlit("from");
        reveal_strlit("letters_digits");
        let j = r.formal();
        lemma_plain_options(first, row.formal(), op, each_said(seq![y]), missing.formal());
        assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(j, k) == get(
            first,
            k,
        ) by {
            assert(get(j, k) == get(shaped_as, k));
            assert(get(shaped_as, k) == get(second, k));
        }
        assert(get(j, "match"@) == get(first, "match"@));
        assert(get(j, "as"@) == get(first, "as"@));
        assert(get(j, "elements"@) == get(second, "elements"@));
        assert(get(j, "negated"@) == get(shaped_as, "negated"@));
        assert(get(j, "both_missing"@) == get(first, "both_missing"@));
        lemma_test(first, j, row.formal(), op, each_said(seq![y]), missing.formal(), p);
        missing.lemma_reads();
        case.lemma_reads();
        Elements::Any.lemma_reads();
        lemma_yes();
        if let Op::Word(_, _, part) = op {
            part.lemma_reads();
        }
        let t = p->Test_0;
        let written = each_said(seq![y])->List_0;
        assert(written[0] == y.formal());
        assert(says_term(seq![y][0].formal(), t.values[0]));
    }
    lemma_test_may_be(w, r, row, seq![y], shaped, at, a, seq![b]);
}

// ------------------------------------------------------------------ what the module's test says
/// Whether a word is found in a text, as the operator finds it.
spec fn finds_in(q: Asked, looked: Looked, case: MeansCase, s: Text, v: Value) -> bool {
    v matches Value::Str(t) && held(q, looked, case, t, s)
}

/// Whether one of some values has the word.
spec fn some_finds(q: Asked, looked: Looked, case: MeansCase, s: Text, of: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < of.len() && finds_in(q, looked, case, s, #[trigger] of[i])
}

/// What the test of a row is, of the truth that it finds.
spec fn answered(negated: bool, found: bool) -> Said {
    let t = if found {
        Said::True
    } else {
        Said::False
    };
    if negated {
        not(t)
    } else {
        t
    }
}

/// The comparison of one text with the word.
proof fn lemma_one_text(
    q: Asked,
    looked: Looked,
    how: means::Op,
    case: MeansCase,
    negated: bool,
    t: Value,
    s: Text,
)
    requires
        s.len() > 0,
        scalar(t),
        !(t is Missing),
        match looked {
            Looked::Contains => how is Contains,
            Looked::Starts => how is Prefix,
            Looked::Ends => how is Suffix,
            Looked::Word(part) => how == means::Op::Word(
                means::Choice::Set("letters_digits"@),
                means::Choice::Set(part),
            ),
            Looked::Equal => false,
        },
    ensures
        compare(
            q.env,
            q.own,
            text_shape(
                how,
                case,
                if negated {
                    Truth::True
                } else {
                    Truth::False
                },
                negated,
            ),
            t,
            Value::Str(s),
        ) == (if finds_in(q, looked, case, s, t) {
            Said::True
        } else {
            Said::False
        }),
{
    reveal(test);
    reveal(on_texts);
}

/// A test of a list of texts, each of which is or is not found.
proof fn lemma_test_on_list(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    of: Seq<Value>,
    v: Value,
    found: Seq<Said>,
)
    requires
        p.elements == means::Choice::Set(opentide_semantics::words::Elements::Any),
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        v is Str,
        found.len() == of.len(),
        p.negated is Set,
        p.missing == (if p.negated->Set_0 {
            means::Choice::Set(Said::True)
        } else {
            means::Choice::Set(Said::False)
        }),
        forall|i: int| 0 <= i < of.len() ==> scalar(#[trigger] of[i]) && !(found[i] is Unknown),
        forall|i: int| 0 <= i < of.len() ==> compare(e, own, p, #[trigger] of[i], v) == found[i],
    ensures
        test(e, own, p, Value::List(of), seq![v]) == (if p.negated->Set_0 {
            not(any(found))
        } else {
            any(found)
        }),
{
    hide(compare);
    reveal(test);
    assert(!(seq![v][0] is List));
    lemma_compared_plain(seq![v], opentide_semantics::words::Elements::Any);
    let with = compared_with(seq![v], taken(e, p.elements));
    // Written as `test` writes it, so that it is the same to the prover.
    let matching = |t: Value|
        {
            let each = with.map_values(|b: Value| compare(e, own, p, t, b));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert forall|i: int| 0 <= i < of.len() implies matching(#[trigger] of[i]) == found[i] by {
        let c = compare(e, own, p, of[i], v);
        let each = with.map_values(|b: Value| compare(e, own, p, of[i], b));
        assert(each =~= seq![c]);
        lemma_any_one(c);
    }
    let all = of.map_values(matching);
    assert(all =~= found);
    assert(!found.contains(Said::Unknown));
    if of.len() == 1 {
        assert(one(of[0]) == of[0]);
        assert(one(Value::List(of)) == of[0]);
        lemma_any_one(found[0]);
        assert(found =~= seq![found[0]]);
    }
}

/// `any` of one is that one.
proof fn lemma_any_one(c: Said)
    ensures
        any(seq![c]) == c,
{
    assert(seq![c][0] == c);
}

/// The test of the module's row: whether one of its texts has the word.
proof fn lemma_row_value(
    q: Asked,
    looked: Looked,
    how: means::Op,
    case: MeansCase,
    negated: bool,
    of: Seq<Value>,
    s: Text,
)
    requires
        s.len() > 0,
        forall|i: int| 0 <= i < of.len() ==> scalar(#[trigger] of[i]) && !(of[i] is Missing),
        match looked {
            Looked::Contains => how is Contains,
            Looked::Starts => how is Prefix,
            Looked::Ends => how is Suffix,
            Looked::Word(part) => how == means::Op::Word(
                means::Choice::Set("letters_digits"@),
                means::Choice::Set(part),
            ),
            Looked::Equal => false,
        },
    ensures
        test(
            q.env,
            q.own,
            text_shape(how, case, gives_missing(negated), negated),
            Value::List(of),
            seq![Value::Str(s)],
        ) == answered(negated, some_finds(q, looked, case, s, of)),
{
    let shaped = text_shape(how, case, gives_missing(negated), negated);
    let v = Value::Str(s);
    let hit = Seq::new(of.len(), |i: int| answered(false, finds_in(q, looked, case, s, of[i])));
    assert forall|i: int| 0 <= i < of.len() implies compare(
        q.env,
        q.own,
        shaped,
        #[trigger] of[i],
        v,
    ) == hit[i] by {
        lemma_one_text(q, looked, how, case, negated, of[i], s);
    }
    lemma_test_on_list(q.env, q.own, shaped, of, v, hit);
    assert(any(hit) == answered(false, some_finds(q, looked, case, s, of))) by {
        if some_finds(q, looked, case, s, of) {
            let i = choose|i: int|
                0 <= i < of.len() && finds_in(q, looked, case, s, #[trigger] of[i]);
            assert(hit[i] == Said::True);
        } else {
            assert forall|i: int| 0 <= i < hit.len() implies hit[i] == Said::False by {
                assert(!finds_in(q, looked, case, s, of[i]));
            }
        }
    }
}

// ------------------------------------------------------------------ the row's texts
/// What the module's row is of a record.
spec fn row_texts(row: Record) -> Seq<Value> {
    leaves(Value::Map(row.filter(|c: (Text, Value)| !own(c.0))))
}

/// The leaves of fields that are each one value or nothing.
proof fn lemma_flat(of: Record)
    requires
        forall|i: int| 0 <= i < of.len() ==> scalar((#[trigger] of[i]).1),
    ensures
        forall|j: int|
            0 <= j < leaves(Value::Map(of)).len() ==> scalar(#[trigger] leaves(Value::Map(of))[j])
                && !(leaves(Value::Map(of))[j] is Missing),
        forall|v: Value|
            scalar(v) && !(v is Missing) ==> (#[trigger] leaves(Value::Map(of)).contains(v)
                <==> exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1 == v),
{
    let parts = leaves_under(of);
    assert(leaves(Value::Map(of)) == parts.flatten());
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] parts[i] == (if of[i].1 is Missing {
        Seq::<Value>::empty()
    } else {
        seq![of[i].1]
    }) by {
        assert(parts[i] == leaves(of[i].1));
        assert(scalar(of[i].1));
    }
    lemma_flatten_has(parts);
    let all = parts.flatten();
    assert forall|j: int| 0 <= j < all.len() implies scalar(#[trigger] all[j]) && !(
    all[j] is Missing) by {
        assert(all.contains(all[j]));
        let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(all[j]);
        assert(scalar(of[i].1));
    }
    assert forall|v: Value| scalar(v) && !(v is Missing) implies (#[trigger] all.contains(v)
        <==> exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1 == v) by {
        if all.contains(v) {
            let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(v);
            assert(of[i].1 == v);
        }
        if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1 == v {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1 == v;
            assert(parts[i][0] == v);
            assert(parts[i].contains(v));
        }
    }
}

/// A value is in some parts laid end to end just when one of them has it.
proof fn lemma_flatten_has(parts: Seq<Seq<Value>>)
    ensures
        forall|v: Value| #[trigger]
            parts.flatten().contains(v) <==> exists|i: int|
                0 <= i < parts.len() && (#[trigger] parts[i]).contains(v),
    decreases parts.len(),
{
    if parts.len() == 0 {
        assert(parts.flatten() =~= Seq::<Value>::empty());
    } else {
        let rest = parts.drop_first();
        lemma_flatten_has(rest);
        let (head, tail) = (parts.first(), rest.flatten());
        assert(parts.flatten() == head + tail);
        assert forall|v: Value| #[trigger]
            parts.flatten().contains(v) <==> exists|i: int|
                0 <= i < parts.len() && (#[trigger] parts[i]).contains(v) by {
            if (head + tail).contains(v) {
                let j = choose|j: int| 0 <= j < (head + tail).len() && (head + tail)[j] == v;
                if j < head.len() {
                    assert(head[j] == v);
                    assert(parts[0].contains(v));
                } else {
                    assert(tail[j - head.len()] == v);
                    assert(tail.contains(v));
                    let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).contains(v);
                    assert(parts[i + 1] == rest[i]);
                }
            }
            if exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(v) {
                let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).contains(v);
                if i == 0 {
                    let j = choose|j: int| 0 <= j < head.len() && head[j] == v;
                    assert((head + tail)[j] == v);
                } else {
                    assert(rest[i - 1] == parts[i]);
                    assert(tail.contains(v));
                    let j = choose|j: int| 0 <= j < tail.len() && tail[j] == v;
                    assert((head + tail)[head.len() + j] == v);
                }
            }
        }
    }
}

// ------------------------------------------------------------------ each column's text
/// Whether the fields that are not the module's own are each one value or nothing.
spec fn flat(r: Record) -> bool {
    forall|i: int| 0 <= i < r.len() && !own((#[trigger] r[i]).0) ==> scalar(r[i].1)
}

/// A name's value in such a row is that of the field with the name, and no other.
proof fn lemma_held_text(r: Record, name: Text)
    requires
        flat(r),
        !own(name),
        in_order(r),
    ensures
        !(column(Value::Map(r), name) is Missing) ==> exists|i: int|
            0 <= i < r.len() && #[trigger] r[i] == (name, column(Value::Map(r), name)),
        forall|i: int|
            0 <= i < r.len() && (#[trigger] r[i]).0 == name ==> column(Value::Map(r), name)
                == r[i].1,
{
    reveal(column);
    reveal(in_order);
    lemma_at(r, name);
    let at = place(r, name);
    if at < 0 {
        lemma_below_missing(r, name, name.len());
    }
    assert forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name implies column(
        Value::Map(r),
        name,
    ) == r[i].1 by {
        if at != i {
            lemma_tied(name);
            if at < i {
                assert(texts(r[at].0, r[i].0) is Before);
            } else {
                assert(texts(r[i].0, r[at].0) is Before);
            }
        }
    }
}

/// A text is not before itself.
proof fn lemma_tied(a: Text)
    ensures
        texts(a, a) is Tied,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_tied(a.skip(1));
    }
}

/// What a column of the query reads as in the row: its text, or the empty one.
spec fn word_of(q: Asked, k: int) -> Text {
    match column(Value::Map(q.row), kept_as(q.stored, q.columns[k].0)) {
        Value::Str(t) => t,
        _ => Seq::empty(),
    }
}

/// The empty text has no word that is not empty.
proof fn lemma_empty_finds(q: Asked, looked: Looked, case: MeansCase, s: Text)
    requires
        s.len() > 0,
        is_plain_look(looked),
        case is Exact || case is Ascii,
    ensures
        !held(q, looked, case, Seq::empty(), s),
{
    let e = Seq::<char>::empty();
    assert(fold(case, e) =~= e);
    assert(fold(case, s).len() == s.len());
    let w = fold(case, s);
    if looked is Contains {
        assert(!contains(e, w)) by {
            assert forall|at: int| 0 <= at <= e.len() implies !starts(#[trigger] e.skip(at), w) by {
                assert(e.skip(at).len() == 0);
            }
        }
    }
    assert(!starts(e, w));
    assert(!ends(e, w));
    reveal(has_word);
}

/// A column has the word just when some text of the module's row has it.
proof fn lemma_columns_are_texts(q: Asked, looked: Looked, case: MeansCase, s: Text)
    requires
        of_plain(q),
        s.len() > 0,
        is_plain_look(looked),
        case is Exact || case is Ascii,
    ensures
        forall|i: int|
            0 <= i < row_texts(q.row).len() ==> scalar(#[trigger] row_texts(q.row)[i]) && !(
            row_texts(q.row)[i] is Missing),
        some_finds(q, looked, case, s, row_texts(q.row)) == exists|k: int|
            0 <= k < q.columns.len() && held(q, looked, case, #[trigger] word_of(q, k), s),
{
    let keep = |c: (Text, Value)| !own(c.0);
    let of = q.row.filter(keep);
    let all = row_texts(q.row);
    assert(flat(q.row)) by {
        assert forall|j: int| 0 <= j < q.row.len() && !own((#[trigger] q.row[j]).0) implies scalar(
            q.row[j].1,
        ) by {
            assert(is_column(q, q.row[j].0));
            let k = choose|k: int|
                0 <= k < q.columns.len() && kept_as(q.stored, (#[trigger] q.columns[k]).0)
                    == q.row[j].0;
            assert(field_fits(q.columns[k].1, q.row[j].1));
        }
    }
    assert forall|i: int| 0 <= i < of.len() implies scalar((#[trigger] of[i]).1) by {
        q.row.lemma_filter_pred(keep, i);
        assert(of.contains(of[i]));
        q.row.lemma_filter_contains_rev(keep, of[i]);
        let j = choose|j: int| 0 <= j < q.row.len() && q.row[j] == of[i];
        assert(!own(q.row[j].0));
    }
    lemma_flat(of);
    if some_finds(q, looked, case, s, all) {
        let i = choose|i: int|
            0 <= i < all.len() && finds_in(q, looked, case, s, #[trigger] all[i]);
        let v = all[i];
        assert(all.contains(v));
        let m = choose|m: int| 0 <= m < of.len() && (#[trigger] of[m]).1 == v;
        q.row.lemma_filter_pred(keep, m);
        assert(of.contains(of[m]));
        q.row.lemma_filter_contains_rev(keep, of[m]);
        let j = choose|j: int| 0 <= j < q.row.len() && q.row[j] == of[m];
        assert(!own(q.row[j].0));
        assert(is_column(q, q.row[j].0));
        let k = choose|k: int|
            0 <= k < q.columns.len() && kept_as(q.stored, (#[trigger] q.columns[k]).0)
                == q.row[j].0;
        lemma_held_text(q.row, q.row[j].0);
        assert(word_of(q, k) == v->Str_0);
    }
    if exists|k: int|
        0 <= k < q.columns.len() && held(q, looked, case, #[trigger] word_of(q, k), s) {
        let k = choose|k: int|
            0 <= k < q.columns.len() && held(q, looked, case, #[trigger] word_of(q, k), s);
        let name = kept_as(q.stored, q.columns[k].0);
        lemma_held_text(q.row, name);
        lemma_empty_finds(q, looked, case, s);
        let t = word_of(q, k);
        let j = choose|j: int| 0 <= j < q.row.len() && #[trigger] q.row[j] == (name, Value::Str(t));
        assert(keep(q.row[j]));
        q.row.lemma_filter_contains(keep, j);
        let m = choose|m: int| 0 <= m < of.len() && of[m] == q.row[j];
        let v = Value::Str(t);
        assert(of[m].1 == v);
        assert(all.contains(v));
        let i = choose|i: int| 0 <= i < all.len() && all[i] == v;
        assert(finds_in(q, looked, case, s, all[i]));
    }
}

/// What one column may answer for a word: whether its text has it.
proof fn lemma_column_says(
    q: Asked,
    written: Text,
    k: int,
    s: Text,
    looked: Looked,
    cs: bool,
    negated: bool,
    how: means::Op,
    case: MeansCase,
)
    requires
        of_plain(q),
        0 <= k < q.columns.len(),
        number_searched(s) is None,
        text_operator(written) == Some((looked, cs, negated)),
        is_plain_look(looked),
        match looked {
            Looked::Contains => how is Contains,
            Looked::Starts => how is Prefix,
            Looked::Ends => how is Suffix,
            Looked::Word(part) => how == means::Op::Word(
                means::Choice::Set("letters_digits"@),
                means::Choice::Set(part),
            ),
            Looked::Equal => false,
        },
        case == (if cs {
            MeansCase::Exact
        } else {
            MeansCase::Ascii
        }),
        s.len() > 0,
        !cs ==> is_ascii_chars(s),
    ensures
        star_column(
            q,
            looked,
            cs,
            q.columns[k].0,
            q.columns[k].1,
            just(Value::Str(s)),
            Type::Str,
            Some(Value::Str(s)),
        )(Ok(answered(false, held(q, looked, case, word_of(q, k), s)))),
{
    let name = q.columns[k].0;
    if q.columns[k].1 != Type::Str {
        lemma_other_says(q, written, k, s, looked, cs, negated, case);
        return;
    }
    let a = read(q, name, Type::Str);
    let t = word_of(q, k);
    assert(a == just(Value::Str(t))) by {
        assert(flat(q.row));
        lemma_held_text(q.row, kept_as(q.stored, name));
        let h = column(Value::Map(q.row), kept_as(q.stored, name));
        assert(h is Str || h is Missing) by {
            if !(h is Missing) {
                let j = choose|j: int|
                    0 <= j < q.row.len() && #[trigger] q.row[j] == (kept_as(q.stored, name), h);
                assert(field_fits(q.columns[k].1, q.row[j].1));
            }
        }
    }
    let b = just(Value::Str(s));
    let missing = if negated {
        Truth::True
    } else {
        Truth::False
    };
    let shaped = text_shape(how, case, answered(negated, false), negated);
    assert(value_converted(q, a, Type::Str, Type::Str) == a);
    assert(texts_only(a));
    let found = held(q, looked, case, t, s);
    let said_here: Fate<Said> = Ok(answered(negated, found));
    lemma_text_close(
        q,
        written,
        a,
        Type::Str,
        s,
        looked,
        cs,
        negated,
        how,
        case,
        answered(negated, false),
    );
    assert(tried(q.env, q.own, shaped, a, seq![b])(said_here)) by {
        let fates = seq![Ok::<Value, Stop>(Value::Str(s))];
        let fa = Ok::<Value, Stop>(Value::Str(t));
        assert(outcomes::drawn(seq![b], fates));
        lemma_drawn_one(fates);
        lemma_one_text(q, looked, how, case, negated, Value::Str(t), s);
        lemma_single(q, how, case, negated, t, s);
        assert(a(fa));
        assert(said_here == compared(q.env, q.own, shaped, fa, outcomes::in_order(fates)));
    }
    let positive = text_test(q, looked, cs, a, Type::Str, b, Type::Str, Some(Value::Str(s)));
    assert(on_text_may(q, written, a, Type::Str, b, Type::Str, Some(Value::Str(s)))(said_here));
    if negated {
        let g = choose|g: Fate<Said>| #[trigger] positive(g) && said_here == turned(g);
        assert(g == Ok::<Said, Stop>(answered(false, found)));
    }
}

/// What a column that is no text may answer: that it has no word.
proof fn lemma_other_says(
    q: Asked,
    written: Text,
    k: int,
    s: Text,
    looked: Looked,
    cs: bool,
    negated: bool,
    case: MeansCase,
)
    requires
        of_plain(q),
        0 <= k < q.columns.len(),
        q.columns[k].1 != Type::Str,
        text_operator(written) == Some((looked, cs, negated)),
        is_plain_look(looked),
        case is Exact || case is Ascii,
        s.len() > 0,
        number_searched(s) is None,
    ensures
        star_column(
            q,
            looked,
            cs,
            q.columns[k].0,
            q.columns[k].1,
            just(Value::Str(s)),
            Type::Str,
            Some(Value::Str(s)),
        )(Ok(answered(false, held(q, looked, case, word_of(q, k), s)))),
{
    let name = q.columns[k].0;
    let ty = q.columns[k].1;
    let kept = kept_as(q.stored, name);
    let h = column(Value::Map(q.row), kept);
    assert(is_searched_type(ty));
    assert(flat(q.row)) by {
        assert forall|j: int| 0 <= j < q.row.len() && !own((#[trigger] q.row[j]).0) implies scalar(
            q.row[j].1,
        ) by {
            assert(is_column(q, q.row[j].0));
            let m = choose|m: int|
                0 <= m < q.columns.len() && kept_as(q.stored, (#[trigger] q.columns[m]).0)
                    == q.row[j].0;
            assert(field_fits(q.columns[m].1, q.row[j].1));
        }
    }
    lemma_held_text(q.row, kept);
    assert(field_fits(ty, h)) by {
        if !(h is Missing) {
            let j = choose|j: int| 0 <= j < q.row.len() && #[trigger] q.row[j] == (kept, h);
            assert(field_fits(q.columns[k].1, q.row[j].1));
        }
    }
    assert(!(h is Str));
    lemma_empty_finds(q, looked, case, s);
    assert(word_of(q, k) =~= Seq::<char>::empty());
    if ty == Type::Int || ty == Type::Long || ty == Type::Real {
        assert(one(h) == h);
        let a = read(q, name, ty);
        assert(a == just(h));
        assert(a(Ok::<Value, Stop>(h)));
    }
}

/// The test of one text against the word.
proof fn lemma_single(q: Asked, how: means::Op, case: MeansCase, negated: bool, t: Text, s: Text)
    requires
        how is Contains || how is Prefix || how is Suffix || how is Word,
    ensures
        test(
            q.env,
            q.own,
            text_shape(how, case, answered(negated, false), negated),
            Value::Str(t),
            seq![Value::Str(s)],
        ) == ({
            let c = compare(
                q.env,
                q.own,
                text_shape(how, case, answered(negated, false), negated),
                Value::Str(t),
                Value::Str(s),
            );
            if c is Unknown {
                answered(negated, false)
            } else if negated {
                not(c)
            } else {
                c
            }
        }),
{
    let shaped = text_shape(how, case, answered(negated, false), negated);
    let v = Value::Str(s);
    assert(!(seq![v][0] is List));
    lemma_compared_plain(seq![v], opentide_semantics::words::Elements::Any);
    let c = compare(q.env, q.own, shaped, Value::Str(t), v);
    let each = seq![v].map_values(|v: Value| compare(q.env, q.own, shaped, Value::Str(t), v));
    assert(each =~= seq![c]);
    assert(any(seq![c]) == c) by {
        assert(seq![c][0] == c);
    }
    reveal(test);
}

/// A field that a record lacks is not there below one either.
proof fn lemma_below_missing(r: Record, name: Text, most: nat)
    requires
        flat(r),
        !own(name),
    ensures
        below(Value::Map(r), name, most) is Missing,
    decreases most,
{
    reveal_with_fuel(below, 2);
    reveal_with_fuel(column, 2);
    if !(most <= 1 || most > name.len()) {
        let at = most - 1;
        let prefix = name.take(at as int);
        let i = place(r, prefix);
        if name[at as int] == '.' && 0 <= i < r.len() {
            lemma_at(r, prefix);
            assert(!own(prefix)) by {
                assert(prefix[0] == name[0]);
                if prefix.len() > 1 {
                    assert(prefix[1] == name[1]);
                }
            }
            assert(scalar(r[i].1));
            assert(column(r[i].1, name.skip(at as int + 1)) is Missing);
        } else {
            lemma_below_missing(r, name, at as nat);
        }
    }
}

// ------------------------------------------------------------------ the whole search
/// The outcomes that `any` of some decided ones is.
proof fn lemma_joined(said: Seq<bool>)
    ensures
        joined_any(said.map_values(|b: bool| Ok::<Said, Stop>(answered(false, b)))) == Ok::<
            Said,
            Stop,
        >(answered(false, said.contains(true))),
{
    let fates = said.map_values(|b: bool| Ok::<Said, Stop>(answered(false, b)));
    let all = said.map_values(|b: bool| answered(false, b));
    lemma_in_order_said(all, all.len());
    assert(all.take(all.len() as int) =~= all);
    let f = |i: int| Ok::<Said, Stop>(all[i]);
    let g = |i: int| fates[i];
    assert(crate::told::exact::in_order(fates) == each_of(fates.len(), g));
    lemma_same_parts(fates.len(), f, g);
    if said.contains(true) {
        let i = choose|i: int| 0 <= i < said.len() && said[i] == true;
        assert(all[i] == Said::True);
    } else {
        assert forall|i: int| 0 <= i < all.len() implies all[i] == Said::False by {
            assert(!said[i]);
        }
    }
}

/// The outcomes of parts that none stops, in order, are their values.
proof fn lemma_in_order_said(all: Seq<Said>, n: nat)
    requires
        n <= all.len(),
    ensures
        each_of(n, |i: int| Ok::<Said, Stop>(all[i])) == Ok::<Seq<Said>, Stop>(all.take(n as int)),
    decreases n,
{
    let f = |i: int| Ok::<Said, Stop>(all[i]);
    if n == 0 {
        assert(all.take(0) =~= Seq::<Said>::empty());
    } else {
        lemma_in_order_said(all, (n - 1) as nat);
        assert(all.take(n - 1).push(all[n - 1]) =~= all.take(n as int));
    }
}

/// Parts that give the same, one by one, give the same in order.
proof fn lemma_same_parts(n: nat, f: spec_fn(int) -> Fate<Said>, g: spec_fn(int) -> Fate<Said>)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] g(i) == f(i),
    ensures
        each_of(n, g) == each_of(n, f),
    decreases n,
{
    if n > 0 {
        lemma_same_parts((n - 1) as nat, f, g);
    }
}

/// A name's place in a record holds the name.
proof fn lemma_at(r: Record, name: Text)
    ensures
        -1 <= place(r, name) < r.len(),
        place(r, name) >= 0 ==> r[place(r, name)].0 == name,
        forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name ==> place(r, name) >= 0,
    decreases r.len(),
{
    if r.len() > 0 && r.last().0 != name {
        lemma_at(r.drop_last(), name);
        assert forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name implies place(r, name)
            >= 0 by {
            assert(r.drop_last()[i] == r[i]);
        }
    }
}

/// A test of the module's row comes to what KQL's `*` does.
pub(super) proof fn lemma_star(
    w: World,
    q: Asked,
    at: Scope,
    r: Predicate,
    row: Term,
    y: Term,
    shaped_as: formal::Json,
    op: Op,
    written: Text,
    s: Text,
    looked: Looked,
    cs: bool,
    negated: bool,
    case: MeansCase,
)
    requires
        asks(q, w, at),
        of_plain(q),
        has_texts(q.columns),
        number_searched(s) is None,
        is_row(row),
        text_operator(written) == Some((looked, cs, negated)),
        is_plain_look(looked),
        s.len() > 0,
        is_ascii_chars(s),
        row_shaped(row, op, seq![y], negated, shaped_as),
        crate::made::dressed(r.formal(), shaped_as),
        match looked {
            Looked::Contains => op matches Op::Contains(of) && of.formal() == case.formal(),
            Looked::Starts => op matches Op::Prefix(of) && of.formal() == case.formal(),
            Looked::Ends => op matches Op::Suffix(of) && of.formal() == case.formal(),
            Looked::Word(part) => op matches Op::Word(of, tokenizer, in_it) && of.formal()
                == case.formal() && tokenizer.formal() == formal::Json::Str("letters_digits"@)
                && in_it == part,
            Looked::Equal => false,
        },
        case == (if cs {
            MeansCase::Exact
        } else {
            MeansCase::Ascii
        }),
        worth_any(w, y, at, just(Value::Str(s))),
    ensures
        may_be(w, r, at, star(q, written, just(Value::Str(s)), Type::Str, Some(Value::Str(s)))),
{
    let how = means_of(op);
    let missing = answered(negated, false);
    let shaped = text_shape(how, case, missing, negated);
    let texts_here = row_texts(q.row);
    let a = just(Value::List(texts_here));
    let b = just(Value::Str(s));
    assert(worth_any(w, row, at, a)) by {
        assert forall|x: means::Term| #[trigger] says_term(row.formal(), x) implies x
            == means::Term::Row by {}
        crate::told::outcomes::drafts::lemma_plain_worth_any(w, row, means::Term::Row, at);
    }
    lemma_row_sides(w, r, row, y, shaped_as, op, how, case, negated, at, a, b);
    let means = star(q, written, b, Type::Str, Some(Value::Str(s)));
    assert forall|f: Fate<Said>| #[trigger]
        tried(w.env, w.module.tokenizers, shaped, a, seq![b])(f) implies means(f) by {
        let (fa, fates) = choose|f1: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger a(f1), outcomes::drawn(seq![b], fates)]
            a(f1) && outcomes::drawn(seq![b], fates) && f == compared(
                q.env,
                q.own,
                shaped,
                f1,
                outcomes::in_order(fates),
            );
        assert(seq![b][0](fates[0]));
        lemma_drawn_one(fates);
        lemma_columns_are_texts(q, looked, case, s);
        lemma_row_value(q, looked, how, case, negated, texts_here, s);
        let found = some_finds(q, looked, case, s, texts_here);
        assert(f == Ok::<Said, Stop>(answered(negated, found)));
        lemma_star_says(q, written, s, looked, cs, negated, how, case);
    }
    lemma_wider_may_be(w, r, at, tried(w.env, w.module.tokenizers, shaped, a, seq![b]), means);
}

/// What `*` may answer: whether some column has the word.
proof fn lemma_star_says(
    q: Asked,
    written: Text,
    s: Text,
    looked: Looked,
    cs: bool,
    negated: bool,
    how: means::Op,
    case: MeansCase,
)
    requires
        of_plain(q),
        // Of a table with no column of texts, a negated search is false (#6083).
        has_texts(q.columns),
        number_searched(s) is None,
        text_operator(written) == Some((looked, cs, negated)),
        is_plain_look(looked),
        match looked {
            Looked::Contains => how is Contains,
            Looked::Starts => how is Prefix,
            Looked::Ends => how is Suffix,
            Looked::Word(part) => how == means::Op::Word(
                means::Choice::Set("letters_digits"@),
                means::Choice::Set(part),
            ),
            Looked::Equal => false,
        },
        case == (if cs {
            MeansCase::Exact
        } else {
            MeansCase::Ascii
        }),
        s.len() > 0,
        !cs ==> is_ascii_chars(s),
    ensures
        star(q, written, just(Value::Str(s)), Type::Str, Some(Value::Str(s)))(
            Ok(
                answered(
                    negated,
                    exists|k: int|
                        0 <= k < q.columns.len() && held(
                            q,
                            looked,
                            case,
                            #[trigger] word_of(q, k),
                            s,
                        ),
                ),
            ),
        ),
{
    let b = just(Value::Str(s));
    let each = |c: (Text, Type)|
        star_column(q, looked, cs, c.0, c.1, b, Type::Str, Some(Value::Str(s)));
    let may = q.columns.map_values(each);
    let said = Seq::new(q.columns.len(), |k: int| held(q, looked, case, word_of(q, k), s));
    let fates = said.map_values(|v: bool| Ok::<Said, Stop>(answered(false, v)));
    assert(drawn(may, fates)) by {
        assert forall|k: int| 0 <= k < may.len() implies may[k](#[trigger] fates[k]) by {
            lemma_column_says(q, written, k, s, looked, cs, negated, how, case);
        }
    }
    lemma_joined(said);
    let found = exists|k: int|
        0 <= k < q.columns.len() && held(q, looked, case, #[trigger] word_of(q, k), s);
    assert(said.contains(true) == found) by {
        if said.contains(true) {
            let k = choose|k: int| 0 <= k < said.len() && said[k] == true;
            assert(held(q, looked, case, word_of(q, k), s));
        }
        if found {
            let k = choose|k: int|
                0 <= k < q.columns.len() && held(q, looked, case, #[trigger] word_of(q, k), s);
            assert(said[k]);
        }
    }
    let positive = any_of(may);
    let g = Ok::<Said, Stop>(answered(false, found));
    assert(positive(g));
    assert(written != "=="@ && written != "!="@) by {
        lemma_no_relation(written);
    }
    if negated {
        let k = choose|k: int| 0 <= k < q.columns.len() && (#[trigger] q.columns[k]).1 is Str;
        assert(can_have(q.columns[k].1, Some(Value::Str(s))));
        assert(turned(g) == Ok::<Said, Stop>(answered(true, found)));
        assert(not_of(positive)(turned(g)));
    }
}

/// `T | where * has "word"`, of a table of a text, a `long` and a `datetime`, is covered.
proof fn check_a_search_of_a_row_is_covered(
    q: Asked,
    t: Tabled,
    e: Expr,
    op: String,
    left: Expr,
    right: Expr,
    rows: Seq<Record>,
)
    requires
        e.says matches Says::Compare(o, l, h) && o == op && *l == left && *h == right,
        op@ == "has"@,
        left.says is Star,
        right.says matches Says::Literal(lit) && (lit.value matches Some((Constant::Text(w), ty))
            && w@ == "word"@ && ty == Type::Str),
        number_searched("word"@) is None,
        // The table has these columns, and its rows no other field.
        t.columns.len() == 3,
        !t.open,
        t.columns[0] == ("name"@, Type::Str),
        t.columns[1] == ("count"@, Type::Long),
        t.columns[2] == ("when"@, Type::Time),
        rows.len() > 0 && all_fit(q, t, rows) && of_plain(at_row(q, t, rows, 0)),
        forall|all: Seq<Record>, i: int|
            (t.may)(Ok(all)) && all_fit(q, t, all) && 0 <= i < all.len() ==> of_plain(
                #[trigger] at_row(q, t, all, i),
            ),
    ensures
        covers_where(q, t, e),
{
    reveal_strlit("has");
    reveal_strlit("word");
    reveal_strlit("==");
    assert(is_ascii_chars("word"@));
    reveal_strlit("$");
    reveal_strlit("name");
    reveal_strlit("count");
    reveal_strlit("when");
    assert("name"@.take(1)[0] == 'n' && "count"@.take(1)[0] == 'c' && "when"@.take(1)[0] == 'w'
        && "$"@[0] == '$');
    assert(t.columns[0].1 is Str);
    assert(is_told_row(t.columns, t.open));
    assert forall|one: Asked|
        of_plain(one) && is_told_row(one.columns, one.open) implies #[trigger] holds(one, e) by {
        assert(type_of(one, right) == Type::Str);
        assert(constant(one, right) == Some(Value::Str("word"@)));
        assert(value(one, right) == just(Value::Str("word"@)));
        assert(!"word"@.contains(','));
        assert(is_word(op@, "word"@));
        assert(covered(one, right));
        reveal(searches_row);
        assert(searches_row(one, op@, right));
        assert(covered(one, e));
        assert(type_of(one, e) == Type::Bool);
    }
    assert(holds(at_row(q, t, rows, 0), e));
}

/// What a search of the row is not covered for, whatever else holds: an open row, a table with no column of texts, and a word with a `,`.
proof fn check_searches_left_out(q: Asked, op: Text, right: Expr, s: Text)
    requires
        constant(q, right) == Some(Value::Str(s)),
        q.open || !has_texts(q.columns) || s.contains(','),
    ensures
        !searches_row(q, op, right),
{
    reveal(searches_row);
}

} // verus!
