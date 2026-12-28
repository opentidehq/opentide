//! `in`, `:`, `like` and `regex`.

#[cfg(verus_keep_ghost)]
use super::asked::followed;
#[cfg(verus_keep_ghost)]
use super::connected::answers;
#[cfg(verus_keep_ghost)]
use super::connected::{every, lemma_every_of, lemma_negated};
use super::kinds::{Kind, as_indexed, converted, is_fraction};
#[cfg(verus_keep_ghost)]
use super::script::sign_value;
use super::script::{Number, signed, whole};
use super::{
    Cond, Lower, any_text, is_condition, is_field, is_minus_zero, is_one_text, literal_of,
    reads_a_field, reads_a_sure_field, texts_but_null,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{bare, listed_literals, listed_null, text_of_how};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{literal_in, type_in};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{has_wildcard, java_differs, matches_all, one_text_in, squashed};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked, asked};
#[cfg(verus_keep_ghost)]
use crate::eql::value::is_nought;
use crate::eql::value::{Folded, Literal, expression, folded, glob, wild};
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
use crate::index::{any_of, negated, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, itself};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each_says, says};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_one_of_tells, lemma_tests_tell, lemma_text_worth, one_meets, tells, true_when, worth,
};
use crate::words::{Case, Dialect, Span, Truth, Wildcards};
use opentide_eql::reading::{Expr, How, Says};
use opentide_lucene::regexp::collapse_quantifiers;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[verus_spec(r => ensures r@ == text_of_how(how))]
const fn how_text(how: How) -> &'static str {
    proof! {
        reveal_strlit("in");
        reveal_strlit("in~");
        reveal_strlit(":");
        reveal_strlit("like");
        reveal_strlit("like~");
        reveal_strlit("regex");
        reveal_strlit("regex~");
    }
    match how {
        How::In => "in",
        How::InFold => "in~",
        How::Is => ":",
        How::Like => "like",
        How::LikeFold => "like~",
        How::Regex => "regex",
        How::RegexFold => "regex~",
    }
}

/// Whether a script's regular expression is one of Java's. The operators only
/// Lucene has mean something else there, and flags in the pattern have no place
/// in a node.
#[verus_spec(r => ensures r == !java_differs(pattern@))]
fn in_java(pattern: &str) -> bool {
    let all = characters(pattern);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == pattern@,
            forall|j: int| 0 <= j < i ==> !lucenes(#[trigger] all@[j]),
            forall|j: int| 0 <= j < i && j + 1 < all@.len() ==> !(#[trigger] all@[j] == '(' && all@[j + 1] == '?'),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let c = all[i];
        if matches!(c, '@' | '~' | '&' | '<' | '>' | '#' | '"') {
            proof! { lemma_differs(pattern@, i as int); }
            return false;
        }
        if c == '(' && i + 1 < all.len() && all[i + 1] == '?' {
            proof! { assert(pattern@[i as int] == '(' && pattern@[i + 1] == '?'); }
            return false;
        }
        i += 1;
    }
    proof! { lemma_same(pattern@); }
    true
}

verus! {

/// Whether some value of `v` is one of these texts.
spec fn among(w: World, case: Option<Case>, v: Value, texts: Seq<String>) -> bool {
    one_meets(
        w.env,
        w.module.tokenizers,
        means::Op::Eq,
        match case {
            Some(case) => case,
            None => Case::Exact,
        },
        v,
        texts.map_values(|t: String| Value::Str(t@)),
    )
}

/// Whether some value of `v` is one of these.
#[verifier::opaque]
spec fn meets(w: World, v: Value, values: Seq<Value>) -> bool {
    one_meets(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, v, values)
}

/// Whether a literal is the number -0.0.
spec fn is_minus_nought(of: Literal) -> bool {
    of.means() matches Written::Real(bits, _) && bits == 0x8000_0000_0000_0000u64
}

/// Whether a literal is the number 0 and not -0.0.
spec fn is_plain_nought(of: Literal) -> bool {
    is_nought(of.means()) && !is_minus_nought(of)
}

#[verifier::opaque]
spec fn has_minus_nought(of: Seq<Literal>) -> bool {
    exists|i: int| 0 <= i < of.len() && is_minus_nought(#[trigger] of[i])
}

#[verifier::opaque]
spec fn has_nought(of: Seq<Literal>) -> bool {
    exists|i: int| 0 <= i < of.len() && is_plain_nought(#[trigger] of[i])
}

/// The values some literals are.
spec fn meant_values(of: Seq<Literal>) -> Seq<Value> {
    of.map_values(|l: Literal| itself(l.means()))
}

proof fn lemma_both_hold(a: bool, b: bool)
    ensures
        every(seq![a, b]) == (a && b),
{
    let both = seq![a, b];
    if every(both) {
        assert(both[0]);
        assert(both[1]);
    }
}

/// What two predicates that are both asked hold.
proof fn lemma_pair(w: World, r: Predicate, of: Seq<Predicate>, at: Scope, a: bool, b: bool)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(of, ps)),
        of.len() == 2,
        true_when(w, of[0], at, a),
        true_when(w, of[1], at, b),
    ensures
        true_when(w, r, at, a && b),
{
    let hold = seq![a, b];
    assert forall|i: int| 0 <= i < of.len() implies true_when(
        w,
        #[trigger] of[i],
        at,
        hold[i],
    ) by {}
    lemma_every_of(w, r, of, at, hold);
    lemma_both_hold(a, b);
}

/// What a script or the index finds of a number `v` in a list: it is equal to
/// one, and it is not the zero that the list does not have. `signed` says that
/// the module knows the sign of `v`, `below`.
spec fn is_listed(w: World, v: Value, below: bool, signed: bool, all: Seq<Literal>) -> bool {
    &&& meets(w, v, meant_values(all))
    &&& !(signed && has_minus_nought(all) != has_nought(all) && meets(w, v, seq![Value::Int(0)])
        && below == has_nought(all))
}

/// Whether some value of `v` is this text.
spec fn meets_in(w: World, case: Case, v: Value, text: Seq<char>) -> bool {
    one_meets(w.env, w.module.tokenizers, means::Op::Eq, case, v, seq![Value::Str(text)])
}

/// Whether a pattern has a wildcard.
spec fn wild_one() -> spec_fn(String) -> bool {
    |t: String| has_wildcard(t@)
}

spec fn plain_one() -> spec_fn(String) -> bool {
    |t: String| !has_wildcard(t@)
}

/// The letter case of a text beside an operator that ignores it, as `folds` has it.
spec fn folding(script: bool) -> Case {
    if script {
        Case::Simple
    } else {
        Case::Ascii
    }
}

/// Whether some value of `v` matches one of some patterns with a wildcard, as
/// `wildcards` writes them: of a script or of the index, in any case of ASCII or
/// as written. Nothing says yet which values these are.
uninterp spec fn matched(
    w: World,
    script: bool,
    ascii: bool,
    v: Value,
    patterns: Seq<String>,
) -> bool;

proof fn lemma_among_none(w: World, case: Option<Case>, v: Value, texts: Seq<String>)
    requires
        texts.len() == 0,
    ensures
        !among(w, case, v, texts),
{
}

/// Whether a character is an operator of Lucene that Java reads otherwise.
spec fn lucenes(c: char) -> bool {
    c == '@' || c == '~' || c == '&' || c == '<' || c == '>' || c == '#' || c == '"'
}

proof fn lemma_differs(p: Seq<char>, i: int)
    requires
        0 <= i < p.len(),
        lucenes(p[i]),
    ensures
        java_differs(p),
{
    assert(p.contains(p[i]));
}

proof fn lemma_same(p: Seq<char>)
    requires
        forall|j: int| 0 <= j < p.len() ==> !lucenes(#[trigger] p[j]),
        forall|j: int| 0 <= j && j + 1 < p.len() ==> !(#[trigger] p[j] == '(' && p[j + 1] == '?'),
    ensures
        !java_differs(p),
{
}

} // verus!

/// Whether a value of a list is `null`: the word, or an optional field, for
/// Elasticsearch refuses a list with a field that an index has.
#[verus_spec(r => ensures r == listed_null(*node))]
const fn is_null_listed(node: &Expr) -> bool {
    matches!(node.says, Says::Null | Says::Field { optional: true, .. })
}

/// The literals of a list, where each value is one or is `null`.
#[verus_spec(r =>
    ensures
        match r {
            Some(all) => all@.len() == nodes@.len() && forall|i: int|
                0 <= i < all@.len() ==> listed_literals(nodes@)[i] == (#[trigger] all@[i]).means()
                    && (literal_in(nodes@[i]) is Some || listed_null(nodes@[i])),
            None => exists|i: int|
                0 <= i < nodes@.len() && literal_in(#[trigger] nodes@[i]) is None && !listed_null(
                    nodes@[i],
                ),
        },
)]
fn listed_of(nodes: &[Expr]) -> Option<Vec<Literal>> {
    let mut all: Vec<Literal> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= nodes@.len(),
            all@.len() == i,
            forall|j: int|
                0 <= j < i ==> listed_literals(nodes@)[j] == (#[trigger] all@[j]).means() && (
                literal_in(nodes@[j]) is Some || listed_null(nodes@[j])),
        decreases nodes@.len() - i,
    ))]
    while i < nodes.len() {
        let node = &nodes[i];
        let literal = if is_null_listed(node) {
            Literal::Null
        } else {
            literal_of(node)?
        };
        all.push(literal);
        i += 1;
    }
    Some(all)
}

/// Each text as a module writes it.
#[verus_spec(r =>
    ensures
        r@.len() == texts@.len(),
        forall|w: World, at: Scope, i: int|
            #![trigger worth(w, r@[i], at, Value::Str(texts@[i]@))]
            0 <= i < texts@.len() ==> worth(w, r@[i], at, Value::Str(texts@[i]@)),
)]
fn text_terms(texts: &[String]) -> Vec<Term> {
    let mut all: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            all@.len() == i,
            forall|w: World, at: Scope, j: int|
                #![trigger worth(w, all@[j], at, Value::Str(texts@[j]@))]
                0 <= j < i ==> worth(w, all@[j], at, Value::Str(texts@[j]@)),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        proof_decl! { let ghost before = all@; }
        let term = Term::text(&texts[i]);
        proof_decl! { let ghost one = term; }
        all.push(term);
        proof! {
            assert forall|w: World, at: Scope, j: int|
                #![trigger worth(w, all@[j], at, Value::Str(texts@[j]@))]
                0 <= j < i + 1 implies worth(w, all@[j], at, Value::Str(texts@[j]@)) by {
                if j < i {
                    assert(all@[j] == before[j]);
                } else {
                    lemma_text_worth(w, one, at, texts@[i as int]@);
                }
            }
        }
        i += 1;
    }
    all
}

/// Whether a value is one of some texts, in the letter case given; exact where
/// none is.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v)]
            worth(w, of, at, v) ==> true_when(w, r, at, among(w, case, v, texts@)),
)]
#[expect(clippy::manual_map, reason = "Verus reads a match, not a closure")]
fn among_texts(of: Term, case: Option<Case>, texts: &[String]) -> Predicate {
    proof_decl! { let ghost tested = of; }
    let values = text_terms(texts);
    proof_decl! { let ghost given = values@; }
    let op = Op::Eq(match case {
        Some(case) => {
            proof! { case.lemma_reads(); }
            Some(Choice::of(case))
        }
        None => None,
    });
    proof_decl! { let ghost asked = op; }
    let r = test(of, op, values);
    proof! {
        let said = texts@.map_values(|t: String| Value::Str(t@));
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, tested, at, v)]
            worth(w, tested, at, v) implies true_when(w, r, at, among(w, case, v, texts@)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies
                tells(w, p, at, among(w, case, v, texts@)) by {
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, said[i]) && !(said[i] is List) by {
                    assert(worth(w, given[i], at, Value::Str(texts@[i]@)));
                }
                lemma_tests_tell(w, p, tested, asked, given, at, v, said);
            }
        }
    }
    r
}

/// Each literal as a module writes it.
#[verus_spec(r =>
    ensures
        r@.len() == all@.len(),
        forall|w: World, at: Scope, i: int|
            #![trigger worth(w, r@[i], at, itself(all@[i].means()))]
            0 <= i < all@.len() ==> worth(w, r@[i], at, itself(all@[i].means())),
)]
fn literal_terms(all: &[Literal]) -> Vec<Term> {
    let mut values: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            values@.len() == i,
            forall|w: World, at: Scope, j: int|
                #![trigger worth(w, values@[j], at, itself(all@[j].means()))]
                0 <= j < i ==> worth(w, values@[j], at, itself(all@[j].means())),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = values@; }
        let term = all[i].term();
        proof_decl! { let ghost one = term; }
        values.push(term);
        proof! {
            assert forall|w: World, at: Scope, j: int|
                #![trigger worth(w, values@[j], at, itself(all@[j].means()))]
                0 <= j < i + 1 implies worth(w, values@[j], at, itself(all@[j].means())) by {
                if j < i {
                    assert(values@[j] == before[j]);
                } else {
                    assert(worth(w, one, at, itself(all@[i as int].means())));
                }
            }
        }
        i += 1;
    }
    values
}

/// Which zeros are among some literals: -0.0, and another one.
#[verus_spec(r => ensures r.0 == has_minus_nought(all@), r.1 == has_nought(all@))]
fn noughts(all: &[Literal]) -> (bool, bool) {
    let (mut minus, mut plus) = (false, false);
    let mut i = 0;
    proof! {
        reveal(has_minus_nought);
        reveal(has_nought);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            minus == exists|j: int| 0 <= j < i && is_minus_nought(#[trigger] all@[j]),
            plus == exists|j: int| 0 <= j < i && is_plain_nought(#[trigger] all@[j]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let literal = &all[i];
        if is_minus_zero(literal) {
            minus = true;
        } else if literal.is_zero() {
            plus = true;
        }
        i += 1;
    }
    (minus, plus)
}

/// Whether a value is equal to one of some literals.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v)]
            worth(w, of, at, v) ==> true_when(w, r, at, meets(w, v, meant_values(all@))),
)]
fn among_literals(of: Term, all: &[Literal]) -> Predicate {
    proof_decl! { let ghost (tested, listed) = (of, meant_values(all@)); }
    let values = literal_terms(all);
    proof_decl! { let ghost given = values@; }
    let r = test(of, Op::Eq(None), values);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, tested, at, v)]
            worth(w, tested, at, v) implies true_when(w, r, at, meets(w, v, listed)) by {
            reveal(meets);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies
                tells(w, p, at, meets(w, v, listed)) by {
                assert forall|j: int| 0 <= j < given.len() implies worth(w, #[trigger] given[j], at, listed[j]) && !(listed[j] is List) by {
                    assert(worth(w, given[j], at, itself(all@[j].means())));
                }
                lemma_tests_tell(w, p, tested, Op::Eq(None), given, at, v, listed);
            }
        }
    }
    r
}

/// Whether a value is not the zero with this sign.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, below: bool|
            #![trigger worth(w, of, at, v), sign_value(below)]
            worth(w, of, at, v) && worth(w, sign, at, sign_value(below)) ==> true_when(
                w,
                r,
                at,
                !(meets(w, v, seq![Value::Int(0)]) && below == minus),
            ),
)]
fn not_that_zero(of: Term, sign: Term, minus: bool) -> Predicate {
    proof_decl! { let ghost (tested, carried) = (of, sign); }
    let nought = vec![whole(0)];
    proof_decl! { let ghost noughts = nought@; }
    let zero = test(of, Op::Eq(None), nought);
    let signed = signed(sign, minus);
    proof_decl! { let ghost (is_zero, is_signed) = (zero, signed); }
    let both = vec![zero, signed];
    proof_decl! { let ghost parts = both@; }
    let that = Predicate::all(both);
    proof_decl! { let ghost excluded = that; }
    let r = negated(that);
    proof! {
        assert forall|w: World, at: Scope, v: Value, below: bool|
            #![trigger worth(w, tested, at, v), sign_value(below)]
            worth(w, tested, at, v) && worth(w, carried, at, sign_value(below)) implies true_when(
                w,
                r,
                at,
                !(meets(w, v, seq![Value::Int(0)]) && below == minus),
            ) by {
            reveal(meets);
            let nil = meets(w, v, seq![Value::Int(0)]);
            assert(true_when(w, is_zero, at, nil)) by {
                assert forall|p: means::Predicate| #[trigger] says(is_zero.formal(), p) implies
                    tells(w, p, at, nil) by {
                    assert(worth(w, noughts[0], at, Value::Int(0)));
                    lemma_tests_tell(w, p, tested, Op::Eq(None), noughts, at, v, seq![Value::Int(0)]);
                }
            }
            assert(true_when(w, is_signed, at, below == minus));
            lemma_pair(w, excluded, parts, at, nil, below == minus);
            lemma_negated(w, r, excluded, at, nil && below == minus);
        }
    }
    r
}

/// Whether a number is one of some literals. Where a zero may be minus zero, a
/// list with one of the two zeros and not the other does not find the other.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, below: bool|
            #![trigger worth(w, of, at, v), sign_value(below)]
            worth(w, of, at, v) && (zeros matches Some(sign) ==> worth(
                w,
                sign,
                at,
                sign_value(below),
            )) ==> true_when(w, r, at, is_listed(w, v, below, zeros is Some, all@)),
)]
fn one_of_literals(of: Term, zeros: Option<Term>, all: &[Literal]) -> Predicate {
    let (minus, plus) = noughts(all);
    proof_decl! { let ghost (tested, carried) = (of, zeros); }
    let same = of.again();
    proof_decl! { let ghost copy = same; }
    let is = among_literals(same, all);
    proof_decl! { let ghost among = is; }
    match zeros {
        Some(zeros) if minus != plus => {
            proof_decl! { let ghost sign = zeros; }
            let out = not_that_zero(of, zeros, plus);
            proof_decl! { let ghost left = out; }
            let pair = vec![is, out];
            proof_decl! { let ghost ends = pair@; }
            let r = Predicate::all(pair);
            proof! {
                assert forall|w: World, at: Scope, v: Value, below: bool|
                    #![trigger worth(w, tested, at, v), sign_value(below)]
                    worth(w, tested, at, v) && worth(w, sign, at, sign_value(below))
                        implies true_when(w, r, at, is_listed(w, v, below, true, all@)) by {
                    let found = meets(w, v, meant_values(all@));
                    let other = !(meets(w, v, seq![Value::Int(0)]) && below == plus);
                    assert(worth(w, copy, at, v));
                    assert(true_when(w, among, at, found));
                    assert(true_when(w, left, at, other));
                    lemma_pair(w, r, ends, at, found, other);
                }
            }
            r
        }
        _ => {
            proof! {
                assert forall|w: World, at: Scope, v: Value, below: bool|
                    #![trigger worth(w, tested, at, v), sign_value(below)]
                    worth(w, tested, at, v) && (carried matches Some(sign) ==> worth(
                        w,
                        sign,
                        at,
                        sign_value(below),
                    )) implies true_when(w, among, at, is_listed(w, v, below, carried is Some, all@)) by {
                    assert(worth(w, copy, at, v));
                    assert(true_when(w, among, at, meets(w, v, meant_values(all@))));
                }
            }
            is
        }
    }
}

/// The same of the index.
// unproved(pending #5241)
fn index_expressions(of: &Term, case: Case, texts: &[String]) -> Option<Predicate> {
    // One text alone is compared with it, in either case of ASCII.
    let one = matches!(texts, [only] if one_text(only).is_some());
    // It makes one operator of a run of `*`, `+` and `?` before it reads
    // the pattern, so that `**` is the text `*`, but not where it asks for one text.
    let read: Vec<_> = if one {
        texts.to_vec()
    } else {
        texts.iter().map(|t| collapsed(t)).collect()
    };
    let (case, texts) = if matches!(case, Case::Exact) || one {
        (case, read)
    } else {
        match folded(&read)? {
            Folded::Every(texts) => (Case::Simple, texts),
            Folded::Written(texts) => (Case::Exact, texts),
        }
    };
    let op = Op::Regex(case.into(), Dialect::Lucene, "s", Span::Whole);
    Some(test(of.again(), op, text_terms(&texts)))
}

/// The same of a value a script has. It compares with a text where only that one
/// matches, and else has Java read the patterns, where Java reads them as Lucene
/// does.
#[verus_spec(r =>
    ensures
        texts@.len() == 1 && one_text_in(texts@[0]@) is Some ==> r is Some && forall|
            w: World,
            at: Scope,
            v: Value,
        |
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) ==> true_when(
                w,
                r->0,
                at,
                meets_in(
                    w,
                    if case is Exact {
                        Case::Exact
                    } else {
                        Case::Simple
                    },
                    v,
                    one_text_in(texts@[0]@)->0,
                ),
            ),
        !(texts@.len() == 1 && one_text_in(texts@[0]@) is Some) ==> (r is Some <==> forall|i: int|
            0 <= i < texts@.len() ==> !java_differs((#[trigger] texts@[i])@)),
)]
fn script_expressions(of: &Term, case: Case, texts: &[String]) -> Option<Predicate> {
    let alone = if texts.len() == 1 {
        one_text(&texts[0])
    } else {
        None
    };
    if let Some(text) = alone {
        let folded = if matches!(case, Case::Exact) {
            None
        } else {
            Some(Case::Simple)
        };
        let only = vec![text];
        proof_decl! { let ghost (given, one) = (only@, text@); }
        let same = of.again();
        proof_decl! { let ghost copy = same; }
        let r = among_texts(same, folded, only.as_slice());
        proof! {
            let said = if case is Exact {
                Case::Exact
            } else {
                Case::Simple
            };
            assert(given.map_values(|t: String| Value::Str(t@)) =~= seq![Value::Str(one)]);
            assert forall|w: World, at: Scope, v: Value|
                #![trigger worth(w, *of, at, v)]
                worth(w, *of, at, v) implies true_when(w, r, at, meets_in(w, said, v, one)) by {
                assert(worth(w, copy, at, v));
                assert(among(w, folded, v, given) == meets_in(w, said, v, one));
            }
        }
        return Some(r);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            !(texts@.len() == 1 && one_text_in(texts@[0]@) is Some),
            forall|j: int| 0 <= j < i ==> !java_differs((#[trigger] texts@[j])@),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if !in_java(&texts[i]) {
            return None;
        }
        i += 1;
    }
    let case = Choice::of(case);
    let op = Op::Regex(case, Dialect::Java, "", Span::Whole);
    Some(test(of.again(), op, text_terms(texts)))
}

/// The patterns with a wildcard, and those without one.
#[verus_spec(r =>
    ensures
        r.0@ == texts@.filter(wild_one()),
        r.1@ == texts@.filter(plain_one()),
)]
fn by_wildcard(texts: &[String]) -> (Vec<String>, Vec<String>) {
    let mut wilds: Vec<String> = Vec::new();
    let mut plain: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(texts@.take(0) =~= Seq::<String>::empty());
        assert(texts@.take(0).filter(wild_one()) =~= Seq::<String>::empty());
        assert(texts@.take(0).filter(plain_one()) =~= Seq::<String>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            wilds@ == texts@.take(i as int).filter(wild_one()),
            plain@ == texts@.take(i as int).filter(plain_one()),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        proof! {
            reveal(Seq::filter);
            assert(texts@.take(i + 1).drop_last() =~= texts@.take(i as int));
            assert(texts@.take(i + 1).last() == texts@[i as int]);
        }
        let text = texts[i].clone();
        if wild(&text) {
            wilds.push(text);
        } else {
            plain.push(text);
        }
        i += 1;
    }
    proof! { assert(texts@.take(texts@.len() as int) =~= texts@); }
    (wilds, plain)
}

/// The text a regular expression alone matches, where one does.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(text) => one_text_in(pattern@) == Some(text@),
            None => one_text_in(pattern@) is None,
        },
)]
pub(super) fn one_text(pattern: &str) -> Option<String> {
    opentide_lucene::regexp::the_one_text(pattern)
}

/// Whether a regular expression matches every text.
// unproved(library): Lucene's automaton tells it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == matches_all(pattern@))]
fn every_text(pattern: &str) -> bool {
    opentide_lucene::regexp::matches_everything(pattern) == Some(true)
}

/// A regular expression as the index reads it: a run of `*`, `+` and `?` is one.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == squashed(pattern@, 0, 0))]
fn collapsed(pattern: &str) -> String {
    collapse_quantifiers(pattern)
}

impl Lower<'_> {
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Among { of, negated, how: h, values: v } && *of == *left
                    && negated == negate && h == how && v@ == values@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    pub(super) fn predicate(
        &mut self,
        left: &Expr,
        negate: bool,
        how: How,
        values: &[Expr],
    ) -> Cond {
        // The index is asked about a field, also where the query writes `+f` or
        // `string(f)` of text.
        let left = self.listed_field(left).unwrap_or(left);
        let script = !is_field(left);
        let literals = listed_of(values);
        let texts = literals.as_deref().and_then(texts_but_null);
        if values.iter().any(is_null_listed) {
            let only = values.iter().all(is_null_listed);
            // Elasticsearch takes `null` among the values of `in`, and among
            // those of `:` and `in~` beside a computed text. Else the query fails.
            let text = matches!(how, How::Is | How::InFold) && script && !is_condition(left);
            if how != How::In && !text {
                self.start(false);
                self.value(left);
                let holds = self.boxed_lookup(how, values);
                let of = self.answered(holds, false);
                return Self::turned(of, negate);
            }
            if only {
                self.s.leave_out(left.at, "nothing is equal to `null`");
                // `in` is neither true nor false of `null` alone, and `not in` too, and so
                // is each of what reads no field.
                return if how == How::In || !reads_a_field(left) {
                    Cond::none()
                } else if !reads_a_sure_field(left) {
                    self.start(true);
                    self.value(left);
                    let of = self.answered(Predicate::literal(Truth::False), true);
                    Self::turned(of, negate)
                } else {
                    Self::turned(Cond::sure(Predicate::literal(Truth::False)), negate)
                };
            }
        }
        let pattern = matches!(how, How::Is | How::Like | How::LikeFold);
        let regex = matches!(how, How::Regex | How::RegexFold);
        let every = texts.as_ref().is_some_and(|texts| {
            if regex {
                every_text(&texts.join("|"))
            } else {
                // The index is asked for each pattern of a list, and so is a constant
                // but by `like`.
                let joined = script && (reads_a_field(left) || how == How::Like);
                let any = joined || texts.len() == 1;
                pattern && any && texts.iter().any(|t| any_text(t))
            }
        });
        if every {
            // It has a value, whichever.
            self.start(script);
            let holds = Predicate::present(self.value(left).term);
            let has = self.answered(holds, false);
            return Self::turned(has, negate);
        }
        let equals = is_one_text(how, values);
        self.start(script);
        let holds = self.looked_up(left, how, values, literals, texts);
        let mut of = self.answered(holds, !equals);
        if !equals {
            let null = values.iter().any(is_null_listed);
            of = self.of_constants(of, &[left], null);
        }
        Self::turned(of, negate)
    }

    /// The field a value is, where the index is asked about one: also `+f`, and
    /// `string(f)` of a field of text.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> match r {
                    Some(f) => *f == bare(q, *node) && f.says is Field
                        && (type_in(q, *node) is Text <==> type_in(q, *f) is Text),
                    None => !(bare(q, *node).says is Field),
                },
        decreases node,
    )]
    fn listed_field<'e>(&self, node: &'e Expr) -> Option<&'e Expr> {
        match &node.says {
            Says::Field { .. } => Some(node),
            Says::Signed { minus: false, of } => self.listed_field(of),
            Says::Call { name, args, .. } if name.as_str() == "string" && args.len() == 1 => {
                let field = self.listed_field(&args[0])?;
                match &field.says {
                    Says::Field { name, .. }
                        if matches!(self.ty(self.stands_for(name)), Ty::Text) =>
                    {
                        Some(field)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether a value is among some, by an operator.
    // unproved(pending #5241)
    pub(super) fn looked_up(
        &mut self,
        left: &Expr,
        how: How,
        values: &[Expr],
        literals: Option<Vec<Literal>>,
        texts: Option<Vec<String>>,
    ) -> Predicate {
        let script = !is_field(left);
        let folded = matches!(how, How::InFold | How::Is | How::LikeFold | How::RegexFold);
        let kind = self.kind(left);
        self.reads.signs = how == How::In
            && values
                .iter()
                .filter_map(literal_of)
                .any(|literal| literal.is_zero() || script && converted(kind, literal).is_zero());
        let Number {
            val: of,
            sign: zeros,
        } = self.number(left);
        // What reads no field is compared as it is, but with a plain text.
        let constant = !reads_a_field(left);
        let case = if folded { self.folds() } else { Case::Exact };
        match (how, literals, texts) {
            (How::In, Some(all), _) => {
                // In an `or` it makes `==` of one value.
                let mut each = all.iter();
                let one = each
                    .next()
                    .is_some_and(|first| each.all(|other| first == other));
                let other = |value: &Expr| self.is_another_in_a_list(left, value);
                if script && one && self.merged.ored && values.iter().any(other) {
                    return self.boxed_lookup(how, values);
                }
                let all = all.into_iter().filter(|l| *l != Literal::Null);
                let mut all: Vec<_> = if script {
                    all.map(|l| converted(kind, l)).collect()
                } else {
                    all.map(|l| as_indexed(kind, l)).collect()
                };
                let minus = all.iter().any(is_minus_zero);
                // A list is read as the type of the value, which rounds a fraction.
                let rounded = script && all.iter().any(is_fraction);
                if kind == Kind::Unknown && (rounded || (minus && !script)) {
                    return self.boxed_lookup(how, values);
                }
                if zeros.is_none() {
                    all.retain(|l| !is_minus_zero(l));
                }
                if all.is_empty() {
                    return self.never(left);
                }
                one_of_literals(of.term, zeros, &all)
            }
            (How::InFold, _, Some(texts)) => among_texts(of.term, Some(case), &texts),
            (How::Is | How::Like | How::LikeFold, _, Some(texts)) => {
                // `like` finds no empty text in the index.
                let empty = script || how == How::Is;
                let texts: Vec<_> = texts
                    .into_iter()
                    .filter(|t| empty || !t.is_empty())
                    .collect();
                self.patterns(&of.term, folded, constant, &texts)
            }
            // An empty pattern among others is read in its own way.
            (How::Regex | How::RegexFold, _, Some(texts))
                if texts.len() == 1 || texts.iter().all(|t| !t.is_empty()) =>
            {
                let case = if folded && !constant {
                    Case::Ascii
                } else {
                    Case::Exact
                };
                match self.expressions(&of.term, case, &texts) {
                    Some(made) => made,
                    None => self.boxed_lookup(how, values),
                }
            }
            _ => self.boxed_lookup(how, values),
        }
    }

    /// A lookup that a box says.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(
                    w,
                    r,
                    at,
                    asked(q, text_of_how(how), old(self).asking),
                ),
    )]
    pub(super) fn boxed_lookup(&mut self, how: How, values: &[Expr]) -> Predicate {
        // What they read is not in the box: this notes each column that the event has.
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values@.len(),
                followed(*old(self), *self),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            // An optional field in a list is `null`, and no column of it is read.
            if !is_null_listed(&values[i]) {
                self.value(&values[i]);
            }
            i += 1;
        }
        let r = self.boxed_part(how_text(how));
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] old(self).fits(q, w, at)
                implies self.fits(q, w, at) by {}
        }
        r
    }

    /// Whether a value matches one of some regular expressions. `None` where no
    /// node says it.
    // unproved(pending #5241)
    fn expressions(&self, of: &Term, case: Case, texts: &[String]) -> Option<Predicate> {
        if self.reads.script.is_none() {
            index_expressions(of, case, texts)
        } else {
            script_expressions(of, case, texts)
        }
    }

    /// Whether a value matches one of some patterns, or is one of the texts among
    /// them. A wildcard beside a constant minds the letter case, whatever the
    /// operator.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, v: Value|
                #![trigger worth(w, *of, at, v)]
                worth(w, *of, at, v) ==> true_when(
                    w,
                    r,
                    at,
                    among(
                        w,
                        if folded {
                            Some(folding(self.reads.script is Some))
                        } else {
                            None
                        },
                        v,
                        texts@.filter(plain_one()),
                    ) || texts@.filter(wild_one()).len() > 0 && matched(
                        w,
                        self.reads.script is Some,
                        folded && !constant,
                        v,
                        texts@.filter(wild_one()),
                    ),
                ),
    )]
    fn patterns(&self, of: &Term, folded: bool, constant: bool, texts: &[String]) -> Predicate {
        let (wild, plain) = by_wildcard(texts);
        let mut found: Vec<Predicate> = Vec::new();
        let same = of.again();
        proof_decl! { let ghost copy = same; }
        if !plain.is_empty() {
            let case = if folded { Some(self.folds()) } else { None };
            found.push(among_texts(same, case, plain.as_slice()));
        }
        proof_decl! { let ghost first = found@; }
        if !wild.is_empty() {
            found.push(self.wildcards(of, folded, constant, wild.as_slice()));
        }
        proof_decl! { let ghost all = found@; }
        let r = any_of(found);
        proof! {
            let script = self.reads.script is Some;
            let case = if folded {
                Some(folding(script))
            } else {
                None::<Case>
            };
            assert forall|w: World, at: Scope, v: Value|
                #![trigger worth(w, *of, at, v)]
                worth(w, *of, at, v) implies true_when(
                    w,
                    r,
                    at,
                    among(w, case, v, plain@) || wild@.len() > 0 && matched(w, script, folded && !constant, v, wild@),
                ) by {
                let a = among(w, case, v, plain@);
                let b = wild@.len() > 0 && matched(w, script, folded && !constant, v, wild@);
                let hold = (if plain@.len() > 0 { seq![a] } else { Seq::<bool>::empty() })
                    + (if wild@.len() > 0 { seq![b] } else { Seq::<bool>::empty() });
                assert(worth(w, copy, at, v));
                if plain@.len() == 0 {
                    lemma_among_none(w, case, v, plain@);
                }
                assert forall|i: int| 0 <= i < all.len() implies true_when(w, #[trigger] all[i], at, hold[i]) by {
                    if plain@.len() > 0 && i == 0 {
                        assert(all[0] == first[0]);
                    }
                }
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, a || b) by {
                    lemma_one_of_tells(w, p, all, at, hold);
                    assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (a || b)) by {
                        if a {
                            assert(hold[0]);
                        }
                        if b {
                            assert(hold[hold.len() - 1]);
                        }
                    }
                }
            }
        }
        r
    }

    /// Whether a value matches one of some patterns with a wildcard.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, v: Value|
                #![trigger worth(w, *of, at, v)]
                worth(w, *of, at, v) ==> true_when(
                    w,
                    r,
                    at,
                    matched(w, self.reads.script is Some, folded && !constant, v, wild@),
                ),
    )]
    fn wildcards(&self, of: &Term, folded: bool, constant: bool, wild: &[String]) -> Predicate {
        let case = if folded && !constant {
            Case::Ascii
        } else {
            Case::Exact
        };
        // A script makes a regular expression of the pattern.
        let script = self.reads.script.is_some();
        let op = if script {
            Op::Regex(case.into(), Dialect::Re2, "", Span::Whole)
        } else {
            Op::Glob(case.into(), Wildcards::StarMark)
        };
        let made = wild.iter().map(|t| {
            let made = if script { expression(t) } else { glob(t) };
            Term::text(&made)
        });
        test(of.again(), op, made.collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lucenes_library_tells_what_a_pattern_matches() {
        assert_eq!(one_text("a").as_deref(), Some("a"));
        assert_eq!(one_text("a*"), None);
        assert!(every_text(".*"));
        assert!(!every_text("a.*"));
        assert_eq!(collapsed("a**+?"), "a*");
        assert_eq!(collapsed("a++"), "a+");
        assert_eq!(collapsed(r"a\*\*[**]"), r"a\*\*[**]");
    }

    #[test]
    fn a_pattern_with_an_operator_of_lucene_is_not_javas() {
        assert!(in_java(r"foo\s.*[0-9]"));
        for not in ["@", "~x", "a&b", "<1-5>", "a#", "\"a\"", "(?i)a"] {
            assert!(!in_java(not), "{not}");
        }
    }
}
