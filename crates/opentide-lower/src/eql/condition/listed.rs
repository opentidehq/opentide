//! `in`, `:`, `like` and `regex`.

#[cfg(verus_keep_ghost)]
use super::asked::followed;
#[cfg(verus_keep_ghost)]
use super::calls::{field_name, field_optional};
#[cfg(verus_keep_ghost)]
use super::connected::{answers, turned_answer};
#[cfg(verus_keep_ghost)]
use super::connected::{every, lemma_every_of, lemma_negated};
#[cfg(verus_keep_ghost)]
use super::kinds::is_sound;
use super::kinds::{Kind, as_indexed, converted, is_fraction};
#[cfg(verus_keep_ghost)]
use super::nulls::one_names;
#[cfg(verus_keep_ghost)]
use super::script::sign_value;
use super::script::{Number, signed, whole};
#[cfg(verus_keep_ghost)]
use super::script::{all_optional, some_sure, views};
#[cfg(verus_keep_ghost)]
use super::shape::{any_mapped, one_text_alone};
#[cfg(verus_keep_ghost)]
use super::shape::{meant, text_views};
use super::{
    Cond, Lower, any_text, is_condition, is_field, is_minus_zero, is_one_text, literal_of,
    reads_a_field, reads_a_sure_field, texts_but_null,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    anywhere, bare, boxed_list, constant, exact, false_of_null, field_kind, finds, finds_in_field,
    indexed_as, listed_box, listed_literals, listed_null, lists_null, mapped_in, number_kind,
    ored_box, scaled_field, takes, text_of_how, unsaid_number, written_minus,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, all_stars, computed, each_squashed, empty_beside, every_expression,
    globbed_in_lines, has_in_lucene, has_wildcard, in_lucene, index_expression, index_finds,
    index_like, index_one, index_regex, java_differs, like_shape, matches_all, names_a_field,
    not_folded, not_read, one_text_in, patterns_in, places_from, reads, run_made,
    some_argument_stops, some_names, squashed, stops, union_of, unsaid_regex, worked,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{literal_in, type_in};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked, asked, is_mapped, value_of};
use crate::eql::value::{Folded, Literal, expression, folded, glob, wild};
#[cfg(verus_keep_ghost)]
use crate::eql::value::{doubled, is_nought};
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::glob;
use crate::index::{any_of, negated, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::Written;
#[cfg(verus_keep_ghost)]
use crate::indexed::itself;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each_says, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_one_of_tells, lemma_present_tells, lemma_regex_op, lemma_tests_tell, lemma_text_worth,
    one_meets, one_of, plain, tells, there, true_when, worth,
};
use crate::unread::ask_mir;
#[cfg(verus_keep_ghost)]
use crate::unread::mir_reads;
use crate::words::{Case, Dialect, Span, Truth, Wildcards};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
use opentide_eql::reading::{Expr, How, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
use opentide_lucene::regexp::collapse_quantifiers;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    are_flags, fold, glob as globbed, joined, read_pattern, regex_matches,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one, scaled as units, two_to};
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
spec fn among_of(w: World, case: Option<Case>, v: Value, texts: Seq<String>) -> bool {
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
pub(super) proof fn lemma_pair(
    w: World,
    r: Predicate,
    of: Seq<Predicate>,
    at: Scope,
    a: bool,
    b: bool,
)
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
/// as written.
#[verifier::opaque]
spec fn matched(w: World, script: bool, ascii: bool, v: Value, patterns: Seq<String>) -> bool {
    let case = if ascii {
        Case::Ascii
    } else {
        Case::Exact
    };
    exists|k: int|
        0 <= k < patterns.len() && if script {
            v matches Value::Str(s) && globbed_in_lines(
                fold(case, s),
                like_shape(fold(case, (#[trigger] patterns[k])@)),
            )
        } else {
            glob::is_like(v, like_shape((#[trigger] patterns[k])@), case)
        }
}

proof fn lemma_among_none(w: World, case: Option<Case>, v: Value, texts: Seq<String>)
    requires
        texts.len() == 0,
    ensures
        !among_of(w, case, v, texts),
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
                    && is_sound(all@[i]) && (literal_in(nodes@[i]) is Some || listed_null(nodes@[i])),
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
                0 <= j < i ==> listed_literals(nodes@)[j] == (#[trigger] all@[j]).means()
                    && is_sound(all@[j]) && (literal_in(nodes@[j]) is Some || listed_null(nodes@[j])),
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
            worth(w, of, at, v) ==> true_when(w, r, at, among_of(w, case, v, texts@)),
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
            worth(w, tested, at, v) implies true_when(w, r, at, among_of(w, case, v, texts@)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies
                tells(w, p, at, among_of(w, case, v, texts@)) by {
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

/// The literals a list asks a number for. `None` where no node says `in`, of a
/// value of an unknown kind.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> is_sound(#[trigger] all@[i]),
    ensures
        !script && !signed ==> match r {
            None => kind is Unknown && exists|i: int|
                0 <= i < all@.len() && written_minus(#[trigger] meant(all@)[i]),
            Some(read) => !(kind is Unknown && exists|i: int|
                0 <= i < all@.len() && written_minus(#[trigger] meant(all@)[i])) && meant(read@)
                == beside_field(kind, meant(all@)).filter(not_minus()),
        },
)]
fn left_beside(all: &[Literal], script: bool, signed: bool, kind: Kind) -> Option<Vec<Literal>> {
    let read = read_beside(all, script, kind);
    let (minus, _) = noughts(read.as_slice());
    // A list is read as the type of the value, which rounds a fraction.
    let rounded = script && any_fraction(read.as_slice());
    proof! {
        if !script {
            lemma_minus_read(kind, meant(all@), read@);
        }
    }
    if matches!(kind, Kind::Unknown) && (rounded || (minus && !script)) {
        return None;
    }
    if signed {
        return Some(read);
    }
    Some(without_minus(read.as_slice()))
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
        zeros is None ==> forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v)]
            worth(w, of, at, v) ==> true_when(w, r, at, meets(w, v, meant_values(all@))),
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
                if carried is None {
                    assert forall|w: World, at: Scope, v: Value|
                        #![trigger worth(w, tested, at, v)]
                        worth(w, tested, at, v) implies true_when(w, among, at, meets(w, v, meant_values(all@))) by {
                        assert(worth(w, copy, at, v));
                    }
                }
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
#[verus_spec(r =>
    ensures
        match r {
            None => unwritten(case is Ascii, text_views(texts@)),
            Some(p) => !unwritten(case is Ascii, text_views(texts@)) && forall|
                q: Asked,
                w: World,
                at: Scope,
                v: Value,
            |
                #![trigger worth(w, *of, at, v), index_regex(q, case is Ascii, v, text_views(texts@))]
                q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v) && asks_each(
                    text_views(texts@),
                ) ==> true_when(w, p, at, index_regex(q, case is Ascii, v, text_views(texts@))),
        },
)]
fn index_expressions(of: &Term, case: Case, texts: &[String]) -> Option<Predicate> {
    let fold = matches!(case, Case::Ascii);
    // One text alone is compared with it, in either case of ASCII.
    let alone = if texts.len() == 1 {
        one_text(&texts[0])
    } else {
        None
    };
    if let Some(text) = alone {
        let how = if fold { Some(Case::Ascii) } else { None };
        let only = vec![text];
        let same = of.again();
        proof_decl! { let ghost (given, said, copy) = (only@, text@, same); }
        let r = among_texts(same, how, only.as_slice());
        proof! {
            let views = text_views(texts@);
            assert(union_of(views) == texts@[0]@);
            assert(given.map_values(|t: String| Value::Str(t@)) =~= seq![Value::Str(said)]);
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger worth(w, *of, at, v), index_regex(q, fold, v, views)]
                q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v)
                    && asks_each(views) implies true_when(w, r, at, index_regex(q, fold, v, views)) by {
                assert(worth(w, copy, at, v));
                assert(among_of(w, how, v, given) == index_regex(q, fold, v, views));
            }
        }
        return Some(r);
    }
    // It makes one operator of a run of `*`, `+` and `?` before it reads
    // the pattern, so that `**` is the text `*`, but not where it asks for one text.
    let read = each_collapsed(texts);
    proof_decl! { let ghost run = read@; }
    if !each_read(fold, read.as_slice()) {
        return None;
    }
    let (how, made) = if fold && !texts.is_empty() {
        match folded(&read)? {
            Folded::Every(made) => (Case::Simple, made),
            Folded::Written(made) => (Case::Exact, made),
        }
    } else {
        (Case::Exact, read)
    };
    let op = Op::Regex(Choice::of(how), Dialect::Lucene, "s", Span::Whole);
    let same = of.again();
    let values = text_terms(&made);
    proof_decl! { let ghost (given, copy) = (values@, same); }
    let r = test(same, op, values);
    proof! {
        let views = text_views(texts@);
        let said = made@.map_values(|t: String| Value::Str(t@));
        assert(text_views(run) == each_squashed(views));
        assert forall|i: int, s: Seq<char>| 0 <= i < made@.len() implies
            #[trigger] in_lucene(run[i]@, fold, s) == lucene_has(made@[i]@, how, s) by {
            if !fold {
                lemma_flag_of_lucene(run[i]@, s);
            }
        }
        assert forall|q: Asked, w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v), index_regex(q, fold, v, views)]
            q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v)
                && asks_each(views) implies true_when(w, r, at, index_regex(q, fold, v, views)) by {
            assert(worth(w, copy, at, v));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies
                tells(w, p, at, index_regex(q, fold, v, views)) by {
                how.lemma_reads();
                lemma_regex_op(how, op, p->Test_0);
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, said[i]) && !(said[i] is List) by {
                    assert(worth(w, given[i], at, Value::Str(made@[i]@)));
                }
                lemma_tests_tell(w, p, copy, op, given, at, v, said);
                lemma_expressions_found(q, fold, how, v, texts@, run, made@);
            }
        }
    }
    Some(r)
}

/// Each expression as the index reads it.
#[verus_spec(r =>
    ensures
        r@.len() == texts@.len(),
        text_views(r@) == each_squashed(text_views(texts@)),
)]
fn each_collapsed(texts: &[String]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            all@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] all@[j])@ == squashed(texts@[j]@, 0, 0),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        all.push(collapsed(&texts[i]));
        i += 1;
    }
    proof! { assert(text_views(all@) =~= each_squashed(text_views(texts@))); }
    all
}

/// Whether the module's reader reads each of some expressions of Lucene.
#[verus_spec(r =>
    ensures
        r == !not_read(fold, text_views(texts@)),
        r ==> forall|i: int| 0 <= i < texts@.len() ==> read_pattern(
            Dialect::Lucene,
            (#[trigger] texts@[i])@,
            "s"@,
            if fold { Case::Ascii } else { Case::Exact },
            Asks::Whole,
        ) is Some,
)]
fn each_read(fold: bool, texts: &[String]) -> bool {
    let case = if fold { Case::Ascii } else { Case::Exact };
    proof_decl! { let ghost views = text_views(texts@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            views == text_views(texts@),
            case == if fold { Case::Ascii } else { Case::Exact },
            forall|j: int| 0 <= j < i ==> mir_reads(
                Dialect::Lucene, #[trigger] views[j], "s"@, case, Asks::Whole),
            forall|j: int| 0 <= j < i ==> read_pattern(
                Dialect::Lucene, (#[trigger] texts@[j])@, "s"@, case, Asks::Whole) is Some,
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if !ask_mir(Dialect::Lucene, &texts[i], "s", case, Asks::Whole) {
            proof! {
                assert(views[i as int] == texts@[i as int]@);
            }
            return false;
        }
        proof! {
            assert(views[i as int] == texts@[i as int]@);
        }
        i += 1;
    }
    true
}

verus! {

/// Whether no node says `regex~` of the index for these patterns.
spec fn unwritten(folded: bool, patterns: Seq<Seq<char>>) -> bool {
    &&& patterns.len() > 0 && !(patterns.len() == 1 && one_text_in(patterns[0]) is Some)
    &&& folded && not_folded(each_squashed(patterns)) || not_read(folded, each_squashed(patterns))
}

/// Whether an expression of a node of the index has the whole of a text.
spec fn lucene_has(pattern: Seq<char>, case: Case, s: Seq<char>) -> Option<bool> {
    match regex_matches(Dialect::Lucene, pattern, "s"@, case, Asks::Whole, s) {
        Some(found) => Some(found.len() > 0),
        None => None,
    }
}

/// Lucene's dialect reads a pattern alike with the option of a node and without one.
proof fn lemma_flag_of_lucene(pattern: Seq<char>, s: Seq<char>)
    ensures
        in_lucene(pattern, false, s) == lucene_has(pattern, Case::Exact, s),
{
    reveal(read_pattern);
    reveal(regex_matches);
    reveal_strlit("s");
    let none = Seq::<char>::empty();
    assert("s"@.len() == 1 && "s"@[0] == 's');
    assert(are_flags(Dialect::Lucene, "s"@));
    assert(are_flags(Dialect::Lucene, none));
    assert(read_pattern(Dialect::Lucene, pattern, none, Case::Exact, Asks::Whole) == read_pattern(
        Dialect::Lucene,
        pattern,
        "s"@,
        Case::Exact,
        Asks::Whole,
    ));
}

/// What the definition's test of one value and one expression is.
proof fn lemma_one_expression(
    e: Env,
    own: Map<Seq<char>, Seq<char>>,
    how: Case,
    a: Value,
    pattern: Seq<char>,
)
    ensures
        (compare(
            e,
            own,
            plain(
                means::Op::Regex(
                    means::Choice::Set(Dialect::Lucene),
                    "s"@,
                    means::Choice::Set(Span::Whole),
                ),
                how,
            ),
            a,
            Value::Str(pattern),
        ) is True) == (one(a) matches Value::Str(s) && lucene_has(pattern, how, s) == Some(true)),
{
    reveal(on_texts);
}

/// The definition's test of the expressions is what the meaning says the index finds.
#[verifier::spinoff_prover]
proof fn lemma_expressions_found(
    q: Asked,
    folded: bool,
    how: Case,
    v: Value,
    texts: Seq<String>,
    run: Seq<String>,
    made: Seq<String>,
)
    requires
        !(texts.len() == 1 && one_text_in(texts[0]@) is Some),
        asks_each(text_views(texts)),
        text_views(run) == each_squashed(text_views(texts)),
        run.len() == texts.len(),
        made.len() == run.len(),
        forall|i: int, s: Seq<char>|
            0 <= i < made.len() ==> #[trigger] in_lucene(run[i]@, folded, s) == lucene_has(
                made[i]@,
                how,
                s,
            ),
    ensures
        index_regex(q, folded, v, text_views(texts)) == one_meets(
            q.env,
            q.own,
            means::Op::Regex(
                means::Choice::Set(Dialect::Lucene),
                "s"@,
                means::Choice::Set(Span::Whole),
            ),
            how,
            v,
            made.map_values(|t: String| Value::Str(t@)),
        ),
{
    let views = text_views(texts);
    let squares = each_squashed(views);
    let op = means::Op::Regex(
        means::Choice::Set(Dialect::Lucene),
        "s"@,
        means::Choice::Set(Span::Whole),
    );
    let all = listed(one(v));
    let values = made.map_values(|t: String| Value::Str(t@));
    assert(texts.len() == views.len());
    assert forall|k: int| 0 <= k < run.len() implies #[trigger] squares[k] == run[k]@ by {
        assert(text_views(run)[k] == run[k]@);
    }
    if texts.len() > 0 {
        assert(index_regex(q, folded, v, views) == index_expression(folded, v, views));
    }
    assert forall|i: int, k: int| 0 <= i < all.len() && 0 <= k < made.len() implies (compare(
        q.env,
        q.own,
        plain(op, how),
        #[trigger] all[i],
        #[trigger] values[k],
    ) is True) == (one(all[i]) matches Value::Str(s) && in_lucene(run[k]@, folded, s) == Some(
        true,
    )) by {
        lemma_one_expression(q.env, q.own, how, all[i], made[k]@);
    }
    if one_meets(q.env, q.own, op, how, v, values) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < values.len() && #[trigger] compare(
                q.env,
                q.own,
                plain(op, how),
                all[i],
                values[k],
            ) is True;
        assert(has_in_lucene(v, squares[k], folded));
    }
    if texts.len() > 0 && index_expression(folded, v, views) {
        let k = choose|k: int|
            0 <= k < squares.len() && has_in_lucene(v, #[trigger] squares[k], folded);
        let i = choose|i: int|
            0 <= i < all.len() && (one(#[trigger] all[i]) matches Value::Str(s) && in_lucene(
                squares[k],
                folded,
                s,
            ) == Some(true));
        assert(compare(q.env, q.own, plain(op, how), all[i], values[k]) is True);
    }
}

/// Whether each pattern of a list is asked for itself: they are not all of every
/// text, none of several is empty, and several are not one text.
spec fn asks_each(patterns: Seq<Seq<char>>) -> bool {
    ||| patterns.len() == 0
    ||| !matches_all(union_of(patterns)) && (patterns.len() == 1 || (forall|i: int|
        0 <= i < patterns.len() ==> (#[trigger] patterns[i]).len() > 0) && one_text_in(
        union_of(patterns),
    ) is None)
}

} // verus!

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
                assert(among_of(w, folded, v, given) == meets_in(w, said, v, one));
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
// unproved(library): Lucene's automaton tells it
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
// unproved(library): `opentide_lucene` rewrites it as Lucene's reading does
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == squashed(pattern@, 0, 0))]
fn collapsed(pattern: &str) -> String {
    collapse_quantifiers(pattern)
}

/// What `in` and its like make of a list.
#[verus_verify]
enum Looked {
    /// What holds of a value that is so.
    Holds(Predicate),
    /// A box says it. `constant`: it has no answer where what it looks for reads
    /// no field and has no value.
    Boxed { constant: bool },
}

/// Whether some value of a list is `null`.
#[verus_spec(r => ensures r == lists_null(values@))]
fn any_null(values: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|j: int| 0 <= j < i ==> !listed_null(#[trigger] values@[j]),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if is_null_listed(&values[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether every value of a list is `null`.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]),
)]
fn all_null(values: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|j: int| 0 <= j < i ==> listed_null(#[trigger] values@[j]),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if !is_null_listed(&values[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether one of some patterns is `*` alone.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < texts@.len() && all_stars((#[trigger] texts@[i])@),
)]
fn some_star(texts: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|j: int| 0 <= j < i ==> !all_stars((#[trigger] texts@[j])@),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if any_text(&texts[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether each pattern is `*` alone, or, `texts_too`, one text.
#[verus_spec(r =>
    ensures
        r == forall|i: int|
            0 <= i < texts@.len() ==> all_stars((#[trigger] texts@[i])@) || texts_too && exact(
                texts@[i]@,
            ),
)]
fn each_settled(texts: &[String], texts_too: bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|j: int|
                0 <= j < i ==> all_stars((#[trigger] texts@[j])@) || texts_too && exact(
                    texts@[j]@,
                ),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        let one = texts_too && !texts[i].is_empty() && !wild(&texts[i]);
        if !(any_text(&texts[i]) || one) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether each text has a character.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < texts@.len() ==> (#[trigger] texts@[i])@.len() > 0,
)]
fn all_filled(texts: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] texts@[j])@.len() > 0,
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        if texts[i].is_empty() {
            return false;
        }
        i += 1;
    }
    true
}

/// Some expressions as one: each in brackets, as alternatives.
#[verus_spec(r => ensures r@ == union_of(text_views(texts@)))]
fn union(texts: &[String]) -> String {
    if texts.len() == 1 {
        return texts[0].clone();
    }
    proof_decl! {
        let ghost wrapped = text_views(texts@).map_values(|p: Seq<char>| "("@ + p + ")"@);
    }
    proof! {
        reveal_strlit("(");
        reveal_strlit(")");
        reveal_strlit("|");
    }
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            wrapped == text_views(texts@).map_values(|p: Seq<char>| "("@ + p + ")"@),
            "("@ == seq!['('],
            ")"@ == seq![')'],
            "|"@ == seq!['|'],
            out@ == joined(wrapped.take(i as int), "|"@),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        proof_decl! { let ghost before = out@; }
        if i > 0 {
            out.push('|');
        }
        out.push('(');
        out.push_str(&texts[i]);
        out.push(')');
        proof! {
            let next = wrapped.take(i + 1);
            assert(next.drop_last() =~= wrapped.take(i as int));
            assert(next.last() == "("@ + texts@[i as int]@ + ")"@);
            if i == 0 {
                assert(out@ =~= next[0]);
            } else {
                assert(out@ =~= before + "|"@ + next.last());
            }
        }
        i += 1;
    }
    proof! { assert(wrapped.take(texts@.len() as int) =~= wrapped); }
    out
}

/// Whether a list is of every value: it has one, whichever. `any`: a `*` alone
/// among its patterns is enough.
#[verus_spec(r =>
    ensures
        r == match texts {
            Some(texts) => if how is Regex || how is RegexFold {
                every_expression(text_views(texts@))
            } else {
                (how is Is || how is Like || how is LikeFold) && (any || texts@.len() == 1) && exists|
                    i: int,
                | 0 <= i < texts@.len() && all_stars((#[trigger] texts@[i])@)
            },
            None => false,
        },
)]
fn of_every_value(how: How, any: bool, texts: Option<&Vec<String>>) -> bool {
    let Some(texts) = texts else {
        return false;
    };
    if matches!(how, How::Regex | How::RegexFold) {
        // An empty expression beside others keeps Elasticsearch from telling.
        let beside = texts.len() != 1 && !all_filled(texts.as_slice());
        proof! {
            let views = text_views(texts@);
            if beside {
                let k = choose|k: int| 0 <= k < texts@.len() && !((#[trigger] texts@[k])@.len() > 0);
                assert(views[k].len() == 0);
            } else if empty_beside(views) {
                let k = choose|k: int| 0 <= k < views.len() && (#[trigger] views[k]).len() == 0;
                assert(texts@[k]@.len() == 0);
            }
        }
        !texts.is_empty() && !beside && every_text(&union(texts.as_slice()))
    } else {
        matches!(how, How::Is | How::Like | How::LikeFold)
            && (any || texts.len() == 1)
            && some_star(texts.as_slice())
    }
}

/// The same literal.
#[verus_spec(r => ensures r.means() == of.means(), is_sound(r) == is_sound(*of))]
fn copied(of: &Literal) -> Literal {
    match of {
        Literal::Null => Literal::Null,
        Literal::Text(text) => Literal::Text(text.clone()),
        Literal::Int(n) => Literal::Int(*n),
        Literal::Real(x, java) => Literal::Real(*x, java.clone()),
        Literal::Bool(is) => Literal::Bool(*is),
    }
}

/// The literals but minus zero, which no field holds.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> is_sound(#[trigger] all@[i]),
    ensures
        forall|i: int| 0 <= i < r@.len() ==> is_sound(#[trigger] r@[i]),
        meant(r@) == meant(all@).filter(not_minus()),
)]
fn without_minus(all: &[Literal]) -> Vec<Literal> {
    let mut kept: Vec<Literal> = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(meant(all@).take(0).filter(not_minus()) =~= Seq::<Written>::empty());
        assert(meant(kept@) =~= Seq::<Written>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < all@.len() ==> is_sound(#[trigger] all@[j]),
            forall|j: int| 0 <= j < kept@.len() ==> is_sound(#[trigger] kept@[j]),
            meant(kept@) == meant(all@).take(i as int).filter(not_minus()),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = kept@; }
        proof! {
            reveal(Seq::filter);
            assert(meant(all@).take(i + 1).drop_last() =~= meant(all@).take(i as int));
            assert(meant(all@).take(i + 1).last() == all@[i as int].means());
        }
        if !is_minus_zero(&all[i]) {
            kept.push(copied(&all[i]));
            proof! { assert(meant(kept@) =~= meant(before).push(all@[i as int].means())); }
        }
        i += 1;
    }
    proof! { assert(meant(all@).take(all@.len() as int) =~= meant(all@)); }
    kept
}

verus! {

spec fn not_minus() -> spec_fn(Written) -> bool {
    |w: Written| !written_minus(w)
}

} // verus!

/// Whether some literal of a list is a number that is not whole.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < all@.len() && is_part(#[trigger] all@[i].means()),
)]
fn any_fraction(all: &[Literal]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < i ==> !is_part(#[trigger] all@[j].means()),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if is_fraction(&all[i]) {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a literal is a number that is not whole.
spec fn is_part(of: Written) -> bool {
    of matches Written::Real(bits, _) && units(bits) % (two_to(1074) as int) != 0
}

} // verus!

/// Whether some literal of a list is 0 as it is read, so that its sign matters.
#[verus_verify]
fn any_zero(values: &[Expr], script: bool, kind: Kind) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= values@.len(),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        let zero = match literal_of(&values[i]) {
            Some(literal) => literal.is_zero() || script && converted(kind, literal).is_zero(),
            None => false,
        };
        if zero {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the literals of a list are one value.
#[verus_verify]
fn one_literal(all: &[Literal]) -> bool {
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] != all[0] {
            return false;
        }
        i += 1;
    }
    !all.is_empty()
}

verus! {

/// The literals that are not `null`, as a field of a kind reads them.
spec fn beside_field(kind: Kind, of: Seq<Written>) -> Seq<Written> {
    of.filter(not_null()).map_values(|w: Written| indexed_as(kind.means(), w))
}

spec fn not_null() -> spec_fn(Written) -> bool {
    |w: Written| !(w is Null)
}

} // verus!

/// The literals that are not `null`, as a list reads them beside a value of a kind.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> is_sound(#[trigger] all@[i]),
    ensures
        forall|i: int| 0 <= i < r@.len() ==> is_sound(#[trigger] r@[i]),
        !script ==> meant(r@) == beside_field(kind, meant(all@)),
)]
fn read_beside(all: &[Literal], script: bool, kind: Kind) -> Vec<Literal> {
    let mut read: Vec<Literal> = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(meant(all@).take(0).filter(not_null()) =~= Seq::<Written>::empty());
        assert(meant(read@) =~= beside_field(kind, meant(all@).take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int| 0 <= j < all@.len() ==> is_sound(#[trigger] all@[j]),
            forall|j: int| 0 <= j < read@.len() ==> is_sound(#[trigger] read@[j]),
            !script ==> meant(read@) == beside_field(kind, meant(all@).take(i as int)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = read@; }
        proof! {
            reveal(Seq::filter);
            assert(meant(all@).take(i + 1).drop_last() =~= meant(all@).take(i as int));
            assert(meant(all@).take(i + 1).last() == all@[i as int].means());
        }
        if !matches!(all[i], Literal::Null) {
            let one = copied(&all[i]);
            let one = if script {
                converted(kind, one)
            } else {
                as_indexed(kind, one)
            };
            read.push(one);
            proof! {
                if !script {
                    assert(meant(read@) =~= meant(before).push(indexed_as(kind.means(), all@[i as int].means())));
                    assert(meant(read@) =~= beside_field(kind, meant(all@).take(i + 1)));
                }
            }
        }
        proof! {
            if !script && all@[i as int] is Null {
                assert(meant(read@) =~= beside_field(kind, meant(all@).take(i + 1)));
            }
        }
        i += 1;
    }
    proof! { assert(meant(all@).take(all@.len() as int) =~= meant(all@)); }
    read
}

/// The texts a pattern operator looks for: `empty`, the empty one too.
#[verus_spec(r =>
    ensures
        text_views(r@) == text_views(texts@).filter(kept_text(empty)),
)]
fn kept_texts(texts: &[String], empty: bool) -> Vec<String> {
    let mut kept: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(text_views(texts@).take(0).filter(kept_text(empty)) =~= Seq::<Seq<char>>::empty());
        assert(text_views(kept@) =~= Seq::<Seq<char>>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            text_views(kept@) == text_views(texts@).take(i as int).filter(kept_text(empty)),
        decreases texts@.len() - i,
    ))]
    while i < texts.len() {
        proof_decl! { let ghost before = kept@; }
        proof! {
            reveal(Seq::filter);
            assert(text_views(texts@).take(i + 1).drop_last() =~= text_views(texts@).take(i as int));
            assert(text_views(texts@).take(i + 1).last() == texts@[i as int]@);
        }
        if empty || !texts[i].is_empty() {
            let text = texts[i].clone();
            kept.push(text);
            proof! { assert(text_views(kept@) =~= text_views(before).push(texts@[i as int]@)); }
        }
        i += 1;
    }
    proof! { assert(text_views(texts@).take(texts@.len() as int) =~= text_views(texts@)); }
    kept
}

verus! {

spec fn kept_text(empty: bool) -> spec_fn(Seq<char>) -> bool {
    |t: Seq<char>| empty || t.len() > 0
}

/// Whether what `keep` leaves has one that is so is whether one is kept and so.
proof fn lemma_filtered<T>(s: Seq<T>, keep: spec_fn(T) -> bool, is: spec_fn(T) -> bool)
    ensures
        (exists|i: int| 0 <= i < s.filter(keep).len() && is(#[trigger] s.filter(keep)[i])) == (
        exists|i: int| 0 <= i < s.len() && keep(#[trigger] s[i]) && is(s[i])),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        lemma_filtered(less, keep, is);
        let (all, had) = (s.filter(keep), less.filter(keep));
        assert(all == if keep(s.last()) {
            had.push(s.last())
        } else {
            had
        });
        if exists|i: int| 0 <= i < all.len() && is(#[trigger] all[i]) {
            let i = choose|i: int| 0 <= i < all.len() && is(#[trigger] all[i]);
            if i < had.len() {
                assert(had[i] == all[i]);
                let j = choose|j: int|
                    0 <= j < less.len() && keep(#[trigger] less[j]) && is(less[j]);
                assert(s[j] == less[j]);
            } else {
                assert(s[s.len() - 1] == all[i]);
            }
        }
        if exists|i: int| 0 <= i < s.len() && keep(#[trigger] s[i]) && is(s[i]) {
            let i = choose|i: int| 0 <= i < s.len() && keep(#[trigger] s[i]) && is(s[i]);
            if i < less.len() {
                assert(less[i] == s[i]);
                let j = choose|j: int| 0 <= j < had.len() && is(#[trigger] had[j]);
                assert(all[j] == had[j]);
            } else {
                assert(all[all.len() - 1] == s.last());
            }
        }
    }
}

/// Whether some value of `v` is one of some values is whether it is one of them.
proof fn lemma_meets_each(w: World, case: Case, v: Value, values: Seq<Value>)
    ensures
        one_meets(w.env, w.module.tokenizers, means::Op::Eq, case, v, values) == exists|k: int|
            0 <= k < values.len() && one_meets(
                w.env,
                w.module.tokenizers,
                means::Op::Eq,
                case,
                v,
                seq![#[trigger] values[k]],
            ),
{
    let (e, own) = (w.env, w.module.tokenizers);
    if one_meets(e, own, means::Op::Eq, case, v, values) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(v)).len() && 0 <= j < values.len() && #[trigger] compare(
                e,
                own,
                plain(means::Op::Eq, case),
                listed(one(v))[i],
                values[j],
            ) is True;
        assert(seq![values[j]][0] == values[j]);
        assert(compare(
            e,
            own,
            plain(means::Op::Eq, case),
            listed(one(v))[i],
            seq![values[j]][0],
        ) is True);
        assert(one_meets(e, own, means::Op::Eq, case, v, seq![values[j]]));
    }
    if exists|k: int|
        0 <= k < values.len() && one_meets(
            e,
            own,
            means::Op::Eq,
            case,
            v,
            seq![#[trigger] values[k]],
        ) {
        let k = choose|k: int|
            0 <= k < values.len() && one_meets(
                e,
                own,
                means::Op::Eq,
                case,
                v,
                seq![#[trigger] values[k]],
            );
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(v)).len() && 0 <= j < seq![values[k]].len() && #[trigger] compare(
                e,
                own,
                plain(means::Op::Eq, case),
                listed(one(v))[i],
                seq![values[k]][j],
            ) is True;
        assert(compare(e, own, plain(means::Op::Eq, case), listed(one(v))[i], values[k]) is True);
    }
}

/// `in` of a field: it finds what is equal to one of the literals.
proof fn lemma_in_field(q: Asked, w: World, v: Value, own: Seq<Written>, all: Seq<Written>)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        all == own.filter(not_null()),
    ensures
        meets(w, v, all.map_values(|of: Written| itself(of))) == index_finds(q, How::In, v, own),
{
    reveal(meets);
    let values = all.map_values(|of: Written| itself(of));
    let is = |of: Written| one_meets(q.env, q.own, means::Op::Eq, Case::Exact, v, seq![itself(of)]);
    lemma_meets_each(w, Case::Exact, v, values);
    lemma_filtered(own, not_null(), is);
    assert((exists|k: int|
        0 <= k < values.len() && one_meets(
            w.env,
            w.module.tokenizers,
            means::Op::Eq,
            Case::Exact,
            v,
            seq![#[trigger] values[k]],
        )) == (exists|i: int| 0 <= i < all.len() && is(#[trigger] all[i]))) by {
        assert forall|k: int| 0 <= k < values.len() implies #[trigger] values[k] == itself(
            all[k],
        ) by {}
        if exists|i: int| 0 <= i < all.len() && is(#[trigger] all[i]) {
            let i = choose|i: int| 0 <= i < all.len() && is(#[trigger] all[i]);
            assert(values[i] == itself(all[i]));
        }
    }
    if index_finds(q, How::In, v, own) {
        let i = choose|i: int| 0 <= i < own.len() && index_one(q, How::In, v, #[trigger] own[i]);
        assert(not_null()(own[i]) && is(own[i]));
    }
    if exists|i: int| 0 <= i < own.len() && not_null()(#[trigger] own[i]) && is(own[i]) {
        let i = choose|i: int| 0 <= i < own.len() && not_null()(#[trigger] own[i]) && is(own[i]);
        assert(index_one(q, How::In, v, own[i]));
    }
}

/// Whether the literals are texts and `null`, and these the texts.
spec fn texts_of(among: Seq<Written>, texts: Seq<Seq<char>>) -> bool {
    &&& texts == patterns_in(among)
    &&& forall|i: int| 0 <= i < among.len() ==> (#[trigger] among[i]) is Text || among[i] is Null
}

/// Some text among the literals is so where one of the texts is.
proof fn lemma_among_texts(
    among: Seq<Written>,
    texts: Seq<Seq<char>>,
    is: spec_fn(Seq<char>) -> bool,
)
    requires
        texts_of(among, texts),
    ensures
        (exists|k: int| 0 <= k < texts.len() && is(#[trigger] texts[k])) == (exists|i: int|
            0 <= i < among.len() && (#[trigger] among[i]) is Text && is(among[i]->Text_0)),
{
    let kept = |of: Written| of is Text;
    let of = among.filter(kept);
    let here = |w: Written| is(w->Text_0);
    lemma_filtered(among, kept, here);
    assert(texts =~= of.map_values(|w: Written| w->Text_0));
    if exists|k: int| 0 <= k < texts.len() && is(#[trigger] texts[k]) {
        let k = choose|k: int| 0 <= k < texts.len() && is(#[trigger] texts[k]);
        assert(here(of[k]));
    }
    if exists|k: int| 0 <= k < of.len() && here(#[trigger] of[k]) {
        let k = choose|k: int| 0 <= k < of.len() && here(#[trigger] of[k]);
        assert(is(texts[k]));
    }
}

/// `in~` of a field: it finds what is one of the texts.
proof fn lemma_in_fold_field(q: Asked, w: World, v: Value, among: Seq<Written>, texts: Seq<String>)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        texts_of(among, text_views(texts)),
    ensures
        among_of(w, Some(Case::Ascii), v, texts) == index_finds(q, How::InFold, v, among),
{
    let values = texts.map_values(|t: String| Value::Str(t@));
    let is = |t: Seq<char>|
        one_meets(q.env, q.own, means::Op::Eq, Case::Ascii, v, seq![Value::Str(t)]);
    let views = text_views(texts);
    lemma_meets_each(w, Case::Ascii, v, values);
    lemma_among_texts(among, views, is);
    assert(among_of(w, Some(Case::Ascii), v, texts) == exists|k: int|
        0 <= k < views.len() && is(#[trigger] views[k])) by {
        assert forall|k: int| 0 <= k < values.len() implies #[trigger] values[k] == Value::Str(
            views[k],
        ) by {}
        if exists|k: int| 0 <= k < views.len() && is(#[trigger] views[k]) {
            let k = choose|k: int| 0 <= k < views.len() && is(#[trigger] views[k]);
            assert(values[k] == Value::Str(views[k]));
        }
    }
    if index_finds(q, How::InFold, v, among) {
        let i = choose|i: int|
            0 <= i < among.len() && index_one(q, How::InFold, v, #[trigger] among[i]);
        assert(among[i] is Text);
    }
    if exists|i: int|
        0 <= i < among.len() && (#[trigger] among[i]) is Text && is(among[i]->Text_0) {
        let i = choose|i: int|
            0 <= i < among.len() && (#[trigger] among[i]) is Text && is(among[i]->Text_0);
        assert(index_one(q, How::InFold, v, among[i]));
    }
}

/// What the module's patterns find of one value is what some kept pattern finds:
/// one without a wildcard is compared, and one with is matched.
proof fn lemma_patterns_kept(
    w: World,
    how: How,
    v: Value,
    kept: Seq<String>,
    found: spec_fn(Seq<char>) -> bool,
)
    requires
        forall|k: int|
            0 <= k < kept.len() ==> found((#[trigger] kept[k])@) == (if has_wildcard(kept[k]@) {
                glob::is_like(
                    v,
                    like_shape(kept[k]@),
                    if how is Like {
                        Case::Exact
                    } else {
                        Case::Ascii
                    },
                )
            } else {
                meets_in(
                    w,
                    if how is Like {
                        Case::Exact
                    } else {
                        Case::Ascii
                    },
                    v,
                    kept[k]@,
                )
            }),
    ensures
        (among_of(
            w,
            if how is Like {
                None
            } else {
                Some(Case::Ascii)
            },
            v,
            kept.filter(plain_one()),
        ) || kept.filter(wild_one()).len() > 0 && matched(
            w,
            false,
            !(how is Like),
            v,
            kept.filter(wild_one()),
        )) == (exists|k: int| 0 <= k < kept.len() && found((#[trigger] kept[k])@)),
{
    let ascii = !(how is Like);
    let case = if ascii {
        Case::Ascii
    } else {
        Case::Exact
    };
    let (plain, wilds) = (kept.filter(plain_one()), kept.filter(wild_one()));
    let among_plain = among_of(
        w,
        if ascii {
            Some(Case::Ascii)
        } else {
            None
        },
        v,
        plain,
    );
    let by_wild = wilds.len() > 0 && matched(w, false, ascii, v, wilds);
    let equal = |t: String| meets_in(w, case, v, t@);
    let like = |t: String| glob::is_like(v, like_shape(t@), case);
    lemma_plain_among(
        w,
        if ascii {
            Some(Case::Ascii)
        } else {
            None
        },
        v,
        plain,
    );
    lemma_filtered(kept, plain_one(), equal);
    lemma_filtered(kept, wild_one(), like);
    lemma_wild_matched(w, ascii, v, wilds);
    let by_kept = exists|k: int| 0 <= k < kept.len() && found((#[trigger] kept[k])@);
    if among_plain {
        let k = choose|k: int|
            0 <= k < kept.len() && plain_one()(#[trigger] kept[k]) && equal(kept[k]);
        assert(found(kept[k]@));
    }
    if by_wild {
        let k = choose|k: int|
            0 <= k < kept.len() && wild_one()(#[trigger] kept[k]) && like(kept[k]);
        assert(found(kept[k]@));
    }
    if by_kept {
        let k = choose|k: int| 0 <= k < kept.len() && found((#[trigger] kept[k])@);
        if has_wildcard(kept[k]@) {
            assert(wild_one()(kept[k]) && like(kept[k]));
        } else {
            assert(plain_one()(kept[k]) && equal(kept[k]));
        }
    }
}

/// Being one of some texts is being one of them.
proof fn lemma_plain_among(w: World, case: Option<Case>, v: Value, texts: Seq<String>)
    ensures
        among_of(w, case, v, texts) == exists|k: int|
            0 <= k < texts.len() && meets_in(
                w,
                match case {
                    Some(case) => case,
                    None => Case::Exact,
                },
                v,
                (#[trigger] texts[k])@,
            ),
{
    let of = match case {
        Some(case) => case,
        None => Case::Exact,
    };
    let values = texts.map_values(|t: String| Value::Str(t@));
    lemma_meets_each(w, of, v, values);
    assert forall|k: int| 0 <= k < values.len() implies #[trigger] values[k] == Value::Str(
        texts[k]@,
    ) by {}
    if exists|k: int| 0 <= k < texts.len() && meets_in(w, of, v, (#[trigger] texts[k])@) {
        let k = choose|k: int| 0 <= k < texts.len() && meets_in(w, of, v, (#[trigger] texts[k])@);
        assert(values[k] == Value::Str(texts[k]@));
    }
}

/// What the kept texts find is what a list of the index finds.
proof fn lemma_kept_index(
    q: Asked,
    how: How,
    v: Value,
    among: Seq<Written>,
    texts: Seq<Seq<char>>,
    kept: Seq<Seq<char>>,
    found: spec_fn(Seq<char>) -> bool,
)
    requires
        how is Is || how is Like || how is LikeFold,
        texts_of(among, texts),
        kept == texts.filter(kept_text(how is Is)),
        forall|k: int|
            0 <= k < texts.len() ==> #[trigger] found(texts[k]) == index_like(q, how, v, texts[k]),
    ensures
        (exists|k: int| 0 <= k < kept.len() && found(#[trigger] kept[k])) == index_finds(
            q,
            how,
            v,
            among,
        ),
{
    let kept_found = |t: Seq<char>| (how is Is || t.len() > 0) && found(t);
    lemma_filtered(texts, kept_text(how is Is), found);
    lemma_among_texts(among, texts, kept_found);
    if exists|i: int|
        0 <= i < texts.len() && kept_text(how is Is)(#[trigger] texts[i]) && found(texts[i]) {
        let i = choose|i: int|
            0 <= i < texts.len() && kept_text(how is Is)(#[trigger] texts[i]) && found(texts[i]);
        assert(kept_found(texts[i]));
    }
    if exists|i: int| 0 <= i < texts.len() && kept_found(#[trigger] texts[i]) {
        let i = choose|i: int| 0 <= i < texts.len() && kept_found(#[trigger] texts[i]);
        assert(kept_text(how is Is)(texts[i]) && found(texts[i]));
    }
    lemma_patterns_index(among, texts);
    if index_finds(q, how, v, among) {
        let i = choose|i: int| 0 <= i < among.len() && index_one(q, how, v, #[trigger] among[i]);
        assert(among[i] is Text);
        let t = among[i]->Text_0;
        assert(exists|k: int| 0 <= k < texts.len() && #[trigger] texts[k] == t);
        let k = choose|k: int| 0 <= k < texts.len() && #[trigger] texts[k] == t;
        assert(found(texts[k]) == index_like(q, how, v, t));
        assert(kept_found(texts[k]));
    }
    if exists|i: int|
        0 <= i < among.len() && (#[trigger] among[i]) is Text && kept_found(among[i]->Text_0) {
        let i = choose|i: int|
            0 <= i < among.len() && (#[trigger] among[i]) is Text && kept_found(among[i]->Text_0);
        let t = among[i]->Text_0;
        assert(exists|k: int| 0 <= k < texts.len() && #[trigger] texts[k] == t);
        let k = choose|k: int| 0 <= k < texts.len() && #[trigger] texts[k] == t;
        assert(found(texts[k]) == index_like(q, how, v, t));
        assert(index_one(q, how, v, among[i]));
    }
}

/// Each text among the literals is one of the texts.
proof fn lemma_patterns_index(among: Seq<Written>, texts: Seq<Seq<char>>)
    requires
        texts_of(among, texts),
    ensures
        forall|i: int|
            0 <= i < among.len() && (#[trigger] among[i]) is Text ==> exists|k: int|
                0 <= k < texts.len() && #[trigger] texts[k] == among[i]->Text_0,
{
    assert forall|i: int| 0 <= i < among.len() && (#[trigger] among[i]) is Text implies exists|
        k: int,
    |
        0 <= k < texts.len() && #[trigger] texts[k] == among[i]->Text_0 by {
        let t = among[i]->Text_0;
        lemma_among_texts(among, texts, |s: Seq<char>| s == t);
        assert((|s: Seq<char>| s == t)(among[i]->Text_0));
    }
}

/// `:`, `like` and `like~` of a field, but for `*` alone: a text without a
/// wildcard is compared, and one with is matched.
proof fn lemma_pattern_field(
    q: Asked,
    w: World,
    how: How,
    v: Value,
    among: Seq<Written>,
    texts: Seq<String>,
    kept: Seq<String>,
)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        how is Is || how is Like || how is LikeFold,
        texts_of(among, text_views(texts)),
        text_views(kept) == text_views(texts).filter(kept_text(how is Is)),
        forall|k: int| 0 <= k < texts.len() ==> !all_stars((#[trigger] texts[k])@),
    ensures
        (among_of(
            w,
            if how is Like {
                None
            } else {
                Some(Case::Ascii)
            },
            v,
            kept.filter(plain_one()),
        ) || kept.filter(wild_one()).len() > 0 && matched(
            w,
            false,
            !(how is Like),
            v,
            kept.filter(wild_one()),
        )) == index_finds(q, how, v, among),
{
    let views = text_views(texts);
    let held = text_views(kept);
    let found = |t: Seq<char>| index_like(q, how, v, t);
    let case = if how is Like {
        Case::Exact
    } else {
        Case::Ascii
    };
    assert forall|k: int| 0 <= k < kept.len() implies found((#[trigger] kept[k])@) == (
    if has_wildcard(kept[k]@) {
        glob::is_like(v, like_shape(kept[k]@), case)
    } else {
        meets_in(w, case, v, kept[k]@)
    }) by {
        let t = kept[k]@;
        assert(held[k] == t);
        let f = |s: Seq<char>| s == t;
        lemma_filtered(views, kept_text(how is Is), f);
        assert(f(held[k]));
        let i = choose|i: int|
            0 <= i < views.len() && kept_text(how is Is)(#[trigger] views[i]) && f(views[i]);
        assert(views[i] == texts[i]@);
        assert(!all_stars(t));
        assert(kept_text(how is Is)(t));
    }
    lemma_patterns_kept(w, how, v, kept, found);
    lemma_kept_index(q, how, v, among, views, held, found);
    assert((exists|k: int| 0 <= k < kept.len() && found((#[trigger] kept[k])@)) == (exists|k: int|
        0 <= k < held.len() && found(#[trigger] held[k]))) by {
        if exists|k: int| 0 <= k < kept.len() && found((#[trigger] kept[k])@) {
            let k = choose|k: int| 0 <= k < kept.len() && found((#[trigger] kept[k])@);
            assert(held[k] == kept[k]@);
        }
        if exists|k: int| 0 <= k < held.len() && found(#[trigger] held[k]) {
            let k = choose|k: int| 0 <= k < held.len() && found(#[trigger] held[k]);
            assert(held[k] == kept[k]@);
        }
    }
}

/// Some pattern with a wildcard matches.
proof fn lemma_wild_matched(w: World, ascii: bool, v: Value, wilds: Seq<String>)
    ensures
        (wilds.len() > 0 && matched(w, false, ascii, v, wilds)) == exists|k: int|
            0 <= k < wilds.len() && glob::is_like(
                v,
                like_shape((#[trigger] wilds[k])@),
                if ascii {
                    Case::Ascii
                } else {
                    Case::Exact
                },
            ),
{
    reveal(matched);
}

/// One of what holds is one of the two that they stand for.
proof fn lemma_one_of_holds(
    w: World,
    r: Predicate,
    of: Seq<Predicate>,
    at: Scope,
    hold: Seq<bool>,
    a: bool,
    b: bool,
)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, of),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
        (exists|i: int| 0 <= i < hold.len() && hold[i]) == (a || b),
    ensures
        true_when(w, r, at, a || b),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        a || b,
    ) by {
        lemma_one_of_tells(w, p, of, at, hold);
    }
}

/// Nothing is one of no values.
proof fn lemma_meets_nothing(w: World, v: Value, values: Seq<Value>)
    requires
        values.len() == 0,
    ensures
        !meets(w, v, values),
{
    reveal(meets);
}

/// What `noughts` and the box of a minus zero see is in the list.
proof fn lemma_minus_read(kind: Kind, among: Seq<Written>, read: Seq<Literal>)
    requires
        meant(read) == beside_field(kind, among),
    ensures
        has_minus_nought(read) == exists|i: int|
            0 <= i < meant(read).len() && written_minus(#[trigger] meant(read)[i]),
        kind is Unknown ==> has_minus_nought(read) == exists|i: int|
            0 <= i < among.len() && written_minus(#[trigger] among[i]),
{
    reveal(has_minus_nought);
    if has_minus_nought(read) {
        let i = choose|i: int| 0 <= i < read.len() && is_minus_nought(#[trigger] read[i]);
        assert(written_minus(meant(read)[i]));
    }
    if exists|i: int| 0 <= i < meant(read).len() && written_minus(#[trigger] meant(read)[i]) {
        let i = choose|i: int|
            0 <= i < meant(read).len() && written_minus(#[trigger] meant(read)[i]);
        assert(is_minus_nought(read[i]));
    }
    if kind is Unknown {
        lemma_minus_listed(among);
        assert(beside_field(Kind::Unknown, among) == beside_field(kind, among));
    }
}

/// The literals that are left beside a field find what `in` of the list does.
proof fn lemma_in_read(
    q: Asked,
    w: World,
    v: Value,
    kind: Kind,
    among: Seq<Written>,
    read: Seq<Literal>,
)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        meant(read) == beside_field(kind, among).filter(not_minus()),
    ensures
        meets(w, v, meant_values(read)) == index_finds(
            q,
            How::In,
            v,
            among.map_values(|x: Written| indexed_as(kind.means(), x)).filter(not_minus()),
        ),
{
    lemma_in_listed(q, w, v, kind, among);
    assert(meant_values(read) =~= meant(read).map_values(|x: Written| itself(x)));
}

/// A filter that keeps each one keeps all.
proof fn lemma_keeps_all<T>(s: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> keep(#[trigger] s[i]),
    ensures
        s.filter(keep) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies keep(#[trigger] less[i]) by {
            assert(less[i] == s[i]);
        }
        lemma_keeps_all(less, keep);
        assert(keep(s[s.len() - 1]));
        assert(less.push(s.last()) =~= s);
    }
}

/// Filtering by one and then another is filtering by the other first.
proof fn lemma_filter_swap<T>(s: Seq<T>, a: spec_fn(T) -> bool, b: spec_fn(T) -> bool)
    ensures
        s.filter(a).filter(b) == s.filter(b).filter(a),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        lemma_filter_swap(less, a, b);
        let x = s.last();
        let (la, lb) = (less.filter(a), less.filter(b));
        assert(s.filter(a) == if a(x) {
            la.push(x)
        } else {
            la
        });
        assert(s.filter(b) == if b(x) {
            lb.push(x)
        } else {
            lb
        });
        assert(la.push(x).drop_last() =~= la);
        assert(lb.push(x).drop_last() =~= lb);
    }
}

/// Filtering what a map gave is mapping what is left, where the map keeps what
/// the filter looks at.
proof fn lemma_map_filter<T>(s: Seq<T>, f: spec_fn(T) -> T, keep: spec_fn(T) -> bool)
    requires
        forall|x: T| #[trigger] keep(f(x)) == keep(x),
    ensures
        s.filter(keep).map_values(f) == s.map_values(f).filter(keep),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        lemma_map_filter(less, f, keep);
        let x = s.last();
        let out = s.map_values(f);
        assert(out.drop_last() =~= less.map_values(f));
        assert(out.last() == f(x));
        assert(keep(f(x)) == keep(x));
        assert(less.filter(keep).push(x).map_values(f) =~= less.filter(keep).map_values(f).push(
            f(x),
        ));
    } else {
        assert(s.filter(keep).map_values(f) =~= s.map_values(f).filter(keep));
    }
}

/// `in` of a field: what is left beside it finds what the list does.
proof fn lemma_in_listed(q: Asked, w: World, v: Value, kind: Kind, among: Seq<Written>)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
    ensures
        meets(
            w,
            v,
            beside_field(kind, among).filter(not_minus()).map_values(|of: Written| itself(of)),
        ) == index_finds(
            q,
            How::In,
            v,
            among.map_values(|x: Written| indexed_as(kind.means(), x)).filter(not_minus()),
        ),
{
    let f = |x: Written| indexed_as(kind.means(), x);
    assert forall|x: Written| #[trigger] not_null()(f(x)) == not_null()(x) by {
        assert((indexed_as(kind.means(), x) is Null) == (x is Null));
    }
    lemma_map_filter(among, f, not_null());
    assert(beside_field(kind, among) =~= among.filter(not_null()).map_values(f));
    let own = among.map_values(f);
    lemma_filter_swap(own, not_null(), not_minus());
    lemma_in_field(q, w, v, own.filter(not_minus()), own.filter(not_minus()).filter(not_null()));
}

/// Where no literal is minus zero, leaving it out leaves all.
proof fn lemma_no_minus(of: Seq<Written>)
    requires
        !(exists|i: int| 0 <= i < of.len() && written_minus(#[trigger] of[i])),
    ensures
        of.filter(not_minus()) == of,
{
    assert forall|i: int| 0 <= i < of.len() implies not_minus()(#[trigger] of[i]) by {
        assert(!written_minus(of[i]));
    }
    lemma_keeps_all(of, not_minus());
}

/// A minus zero among what is left beside a field of an unknown kind is one of
/// the list.
proof fn lemma_minus_listed(among: Seq<Written>)
    ensures
        (exists|i: int|
            0 <= i < beside_field(Kind::Unknown, among).len() && written_minus(
                #[trigger] beside_field(Kind::Unknown, among)[i],
            )) == (exists|i: int| 0 <= i < among.len() && written_minus(#[trigger] among[i])),
{
    let of = beside_field(Kind::Unknown, among);
    let is = |x: Written| written_minus(x);
    lemma_filtered(among, not_null(), is);
    assert(of =~= among.filter(not_null()));
    if exists|i: int| 0 <= i < among.len() && written_minus(#[trigger] among[i]) {
        let i = choose|i: int| 0 <= i < among.len() && written_minus(#[trigger] among[i]);
        assert(not_null()(among[i]) && is(among[i]));
        let k = choose|k: int|
            0 <= k < among.filter(not_null()).len() && is(#[trigger] among.filter(not_null())[k]);
        assert(written_minus(of[k]));
    }
    if exists|i: int| 0 <= i < of.len() && written_minus(#[trigger] of[i]) {
        let i = choose|i: int| 0 <= i < of.len() && written_minus(#[trigger] of[i]);
        assert(is(among.filter(not_null())[i]));
    }
}

} // verus!

verus! {

/// The patterns of a list are one, or none of them is empty.
spec fn none_empty_beside(texts: Seq<String>) -> bool {
    texts.len() == 1 || forall|i: int| 0 <= i < texts.len() ==> (#[trigger] texts[i])@.len() > 0
}

/// Whether a sign is carried beside a value of a field: none is.
spec fn may_be(of: Expr) -> bool {
    !(of.says is Field)
}

/// What a list of a field is asked as, where it is no box of `null`: no pattern
/// is `*` alone, and the expressions are not all of every text.
spec fn asks_field(how: How, values: Seq<Expr>, texts: Option<Vec<String>>) -> bool {
    &&& !(how is In) ==> !lists_null(values)
    &&& texts matches Some(texts) ==> {
        &&& (how is Is || how is Like || how is LikeFold) ==> forall|i: int|
            0 <= i < texts@.len() ==> !all_stars((#[trigger] texts@[i])@)
        &&& (how is Regex || how is RegexFold) ==> !every_expression(text_views(texts@))
    }
}

/// What a list of a field is asked with: `every`, that it finds each value, and
/// `falsy`, that it is false of a missing one.
spec fn asked_as(
    lower: Lower,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    texts: Option<Vec<String>>,
    every: bool,
    falsy: bool,
) -> bool {
    &&& !(how is In) ==> !lists_null(values)
    &&& how is In ==> forall|q: Asked, w: World, at: Scope|
        #![trigger lower.fits(q, w, at)]
        lower.fits(q, w, at) ==> !anywhere(left, scaled_field(q))
    &&& !every ==> asks_field(how, values, texts)
    &&& every ==> forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
        lower.fits(q, w, at) && lower.merged.is_of(whole) ==> !boxed_list(
            q,
            whole,
            how,
            left,
            values,
        ) && !listed_box(q, how, left, values) && finds_in_field(
            q,
            how,
            left,
            listed_literals(values),
        ) == there(value_of(q, field_name(left)))
    &&& takes(how, values) ==> falsy == false_of_null(how, listed_literals(values))
}

/// A list of texts and `null` is of the kind that each operator takes.
proof fn lemma_takes_texts(how: How, values: Seq<Expr>, texts: Seq<String>)
    requires
        texts_of(listed_literals(values), text_views(texts)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
    ensures
        takes(how, values),
{
    assert forall|i: int| 0 <= i < values.len() implies (literal_in(
        #[trigger] values[i],
    ) matches Some(x) && (how is In || x is Text || x is Null)) || listed_null(values[i]) by {
        let among = listed_literals(values);
        assert(among[i] is Text || among[i] is Null);
    }
}

/// A list that a match of its literals does not take is of another kind.
proof fn lemma_takes_not(
    how: How,
    values: Seq<Expr>,
    literals: Option<Vec<Literal>>,
    texts: Option<Vec<String>>,
)
    requires
        read_from(values, literals, texts),
        literals is None || (texts is None && !(how is In)),
    ensures
        !takes(how, values),
{
    if literals is None {
        let i = choose|i: int|
            0 <= i < values.len() && literal_in(#[trigger] values[i]) is None && !listed_null(
                values[i],
            );
        assert(!(literal_in(values[i]) is Some));
    } else {
        let among = listed_literals(values);
        let i = choose|i: int|
            0 <= i < values.len() && !((#[trigger] among[i]) is Text) && !(among[i] is Null);
        assert(literal_in(values[i]) matches Some(x) && x == among[i]);
        assert(!listed_null(values[i]));
    }
}

/// What `in` of a field finds among the literals of a list: each as the field
/// reads it, but minus zero.
spec fn found_in(q: Asked, kind: Kind, v: Value, among: Seq<Written>) -> bool {
    index_finds(
        q,
        How::In,
        v,
        among.map_values(|x: Written| indexed_as(kind.means(), x)).filter(not_minus()),
    )
}

/// `in` of a field: a box of a minus zero beside an unknown kind, and else what
/// the literals as the field reads them find.
proof fn lemma_in_arm(
    q: Asked,
    w: World,
    whole: Expr,
    left: Expr,
    values: Seq<Expr>,
    kind: Kind,
    all: Seq<Literal>,
)
    requires
        left.says is Field,
        !anywhere(left, scaled_field(q)),
        number_kind(q, left) == kind.means(),
        meant(all) == listed_literals(values),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        all.len() == values.len(),
    ensures
        !boxed_list(q, whole, How::In, left, values),
        listed_box(q, How::In, left, values) == (kind is Unknown && exists|i: int|
            0 <= i < all.len() && written_minus(#[trigger] meant(all)[i])),
        finds_in_field(q, How::In, left, listed_literals(values)) == found_in(
            q,
            kind,
            value_of(q, field_name(left)),
            meant(all),
        ),
{
    let among = listed_literals(values);
    assert(takes(How::In, values)) by {
        assert forall|i: int| 0 <= i < values.len() implies (literal_in(
            #[trigger] values[i],
        ) is Some) || listed_null(values[i]) by {}
    }
    assert(bare(q, left) == left);
    let own = field_kind(q, field_name(left), type_in(q, left));
    assert(own == kind.means());
    let f = |x: Written| indexed_as(own, x);
    let g = |x: Written| indexed_as(kind.means(), x);
    assert(among.map_values(f) =~= among.map_values(g));
    let keep = |x: Written| !written_minus(x);
    assert(keep =~= not_minus());
    if kind is Unknown {
        if exists|i: int| 0 <= i < all.len() && written_minus(#[trigger] meant(all)[i]) {
            let i = choose|i: int| 0 <= i < all.len() && written_minus(#[trigger] meant(all)[i]);
            assert(unsaid_number(kind.means(), true, among[i]));
        }
    }
}

/// `in~` of a field finds what is one of the texts.
proof fn lemma_fold_arm(
    q: Asked,
    w: World,
    v: Value,
    whole: Expr,
    left: Expr,
    values: Seq<Expr>,
    texts: Seq<String>,
)
    requires
        left.says is Field,
        v == value_of(q, field_name(left)),
        q.env == w.env,
        q.own == w.module.tokenizers,
        texts_of(listed_literals(values), text_views(texts)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        !lists_null(values),
    ensures
        !boxed_list(q, whole, How::InFold, left, values),
        !listed_box(q, How::InFold, left, values),
        among_of(w, Some(Case::Ascii), v, texts) == finds_in_field(
            q,
            How::InFold,
            left,
            listed_literals(values),
        ),
{
    lemma_texts_kept(listed_literals(values), text_views(texts));
    lemma_takes_texts(How::InFold, values, texts);
    lemma_in_fold_field(q, w, v, listed_literals(values), texts);
    assert(bare(q, left) == left);
}

/// No text and no `null` is a minus zero.
proof fn lemma_texts_kept(among: Seq<Written>, texts: Seq<Seq<char>>)
    requires
        texts_of(among, texts),
    ensures
        among.filter(|x: Written| !written_minus(x)) == among,
{
    let keep = |x: Written| !written_minus(x);
    assert forall|i: int| 0 <= i < among.len() implies keep(#[trigger] among[i]) by {
        assert(among[i] is Text || among[i] is Null);
    }
    lemma_keeps_all(among, keep);
}

/// `:`, `like` and `like~` of a field find what the kept patterns find.
proof fn lemma_pattern_arm(
    q: Asked,
    w: World,
    v: Value,
    whole: Expr,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    texts: Seq<String>,
    kept: Seq<String>,
)
    requires
        how is Is || how is Like || how is LikeFold,
        left.says is Field,
        v == value_of(q, field_name(left)),
        q.env == w.env,
        q.own == w.module.tokenizers,
        texts_of(listed_literals(values), text_views(texts)),
        text_views(kept) == text_views(texts).filter(kept_text(how is Is)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        !lists_null(values),
        forall|k: int| 0 <= k < texts.len() ==> !all_stars((#[trigger] texts[k])@),
    ensures
        !boxed_list(q, whole, how, left, values),
        !listed_box(q, how, left, values),
        (among_of(
            w,
            if how is Like {
                None
            } else {
                Some(Case::Ascii)
            },
            v,
            kept.filter(plain_one()),
        ) || kept.filter(wild_one()).len() > 0 && matched(
            w,
            false,
            !(how is Like),
            v,
            kept.filter(wild_one()),
        )) == finds_in_field(q, how, left, listed_literals(values)),
{
    lemma_texts_kept(listed_literals(values), text_views(texts));
    lemma_takes_texts(how, values, texts);
    lemma_pattern_field(q, w, how, v, listed_literals(values), texts, kept);
    assert(bare(q, left) == left);
}

/// `regex` and `regex~` of a field: what the index finds, and a box where
/// `unsaid_regex` says.
proof fn lemma_regex_arm(
    q: Asked,
    w: World,
    v: Value,
    whole: Expr,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    texts: Seq<String>,
)
    requires
        how is Regex || how is RegexFold,
        left.says is Field,
        v == value_of(q, field_name(left)),
        texts_of(listed_literals(values), text_views(texts)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        !lists_null(values),
        !every_expression(text_views(texts)),
    ensures
        !boxed_list(q, whole, how, left, values),
        !(texts.len() == 1 || forall|i: int|
            0 <= i < texts.len() ==> (#[trigger] texts[i])@.len() > 0) ==> listed_box(
            q,
            how,
            left,
            values,
        ),
        !every_expression(text_views(texts)) ==> listed_box(q, how, left, values) == unsaid_regex(
            how is RegexFold,
            true,
            text_views(texts),
        ),
        finds_in_field(q, how, left, listed_literals(values)) == index_regex(
            q,
            how is RegexFold,
            v,
            text_views(texts),
        ),
{
    let among = listed_literals(values);
    let views = text_views(texts);
    lemma_texts_kept(among, views);
    lemma_takes_texts(how, values, texts);
    assert(bare(q, left) == left);
    assert(views == patterns_in(among));
    if !(texts.len() == 1 || forall|i: int|
        0 <= i < texts.len() ==> (#[trigger] texts[i])@.len() > 0) {
        let i = choose|i: int| 0 <= i < texts.len() && !((#[trigger] texts[i])@.len() > 0);
        assert(views[i].len() == 0);
        assert(empty_beside(views));
        assert(!every_expression(views));
    }
}

/// What `looked_up` gives of a field: a box where the meaning has one, and else
/// what the field is found to have.
spec fn says_listed(lower: Lower, how: How, left: Expr, values: Seq<Expr>, r: Looked) -> bool {
    match r {
        Looked::Boxed { constant } => !constant && forall|
            q: Asked,
            w: World,
            at: Scope,
            whole: Expr,
        |
            #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
            lower.fits(q, w, at) && lower.merged.is_of(whole) ==> boxed_list(
                q,
                whole,
                how,
                left,
                values,
            ) || listed_box(q, how, left, values),
        Looked::Holds(p) => forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
            lower.fits(q, w, at) && lower.merged.is_of(whole) ==> !boxed_list(
                q,
                whole,
                how,
                left,
                values,
            ) && !listed_box(q, how, left, values) && true_when(
                w,
                p,
                at,
                finds_in_field(q, how, left, listed_literals(values)),
            ),
    }
}

/// A term that is what a field has, wherever the lowering fits.
spec fn reads_field(lower: Lower, term: Term, left: Expr) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger lower.fits(q, w, at)]
        lower.fits(q, w, at) ==> worth(w, term, at, value_of(q, field_name(left)))
}

/// Where the texts are read, each value is a literal or an optional field.
proof fn lemma_read(values: Seq<Expr>, literals: Option<Vec<Literal>>, texts: Option<Vec<String>>)
    requires
        read_from(values, literals, texts),
    ensures
        literals is Some ==> forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        texts is Some ==> literals is Some,
{
    if literals is Some {
        let all = literals->0;
        assert forall|i: int| 0 <= i < values.len() implies literal_in(#[trigger] values[i]) is Some
            || listed_null(values[i]) by {
            assert(is_sound(all@[i]));
        }
    }
}

proof fn lemma_in_all(
    lower: Lower,
    term: Term,
    left: Expr,
    values: Seq<Expr>,
    kind: Kind,
    all: Seq<Literal>,
    signed: bool,
    r: Looked,
)
    requires
        left.says is Field,
        reads_field(lower, term, left),
        forall|q: Asked, w: World, at: Scope|
            #![trigger lower.fits(q, w, at)]
            lower.fits(q, w, at) ==> !anywhere(left, scaled_field(q)),
        forall|q: Asked, w: World, at: Scope|
            #![trigger lower.fits(q, w, at)]
            lower.fits(q, w, at) ==> number_kind(q, left) == kind.means() && !signed,
        r matches Looked::Boxed { constant } ==> !constant,
        meant(all) == listed_literals(values),
        all.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        !signed ==> match r {
            Looked::Boxed { constant } => kind is Unknown && exists|i: int|
                0 <= i < all.len() && written_minus(#[trigger] meant(all)[i]),
            Looked::Holds(p) => !(kind is Unknown && exists|i: int|
                0 <= i < all.len() && written_minus(#[trigger] meant(all)[i])) && forall|
                q: Asked,
                w: World,
                at: Scope,
                v: Value,
            |
                #![trigger worth(w, term, at, v), found_in(q, kind, v, meant(all))]
                q.env == w.env && q.own == w.module.tokenizers && worth(w, term, at, v)
                    ==> true_when(w, p, at, found_in(q, kind, v, meant(all))),
        },
    ensures
        says_listed(lower, How::In, left, values, r),
{
    match r {
        Looked::Boxed { constant } => {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
                lower.fits(q, w, at) && lower.merged.is_of(whole) implies listed_box(
                q,
                How::In,
                left,
                values,
            ) by {
                lemma_in_arm(q, w, whole, left, values, kind, all);
            }
        },
        Looked::Holds(p) => {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
                lower.fits(q, w, at) && lower.merged.is_of(whole) implies !boxed_list(
                q,
                whole,
                How::In,
                left,
                values,
            ) && !listed_box(q, How::In, left, values) && true_when(
                w,
                p,
                at,
                finds_in_field(q, How::In, left, listed_literals(values)),
            ) by {
                lemma_in_arm(q, w, whole, left, values, kind, all);
                let v = value_of(q, field_name(left));
                assert(worth(w, term, at, v));
                assert(true_when(w, p, at, found_in(q, kind, v, meant(all))));
            }
        },
    }
}

proof fn lemma_fold_all(
    lower: Lower,
    term: Term,
    left: Expr,
    values: Seq<Expr>,
    texts: Seq<String>,
    r: Looked,
)
    requires
        left.says is Field,
        reads_field(lower, term, left),
        texts_of(listed_literals(values), text_views(texts)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        !lists_null(values),
        r matches Looked::Holds(p) && forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, term, at, v)]
            worth(w, term, at, v) ==> true_when(w, p, at, among_of(w, Some(Case::Ascii), v, texts)),
    ensures
        says_listed(lower, How::InFold, left, values, r),
{
    let p = match r {
        Looked::Holds(p) => p,
        Looked::Boxed { .. } => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
        lower.fits(q, w, at) && lower.merged.is_of(whole) implies !boxed_list(
        q,
        whole,
        How::InFold,
        left,
        values,
    ) && !listed_box(q, How::InFold, left, values) && true_when(
        w,
        p,
        at,
        finds_in_field(q, How::InFold, left, listed_literals(values)),
    ) by {
        let v = value_of(q, field_name(left));
        assert(worth(w, term, at, v));
        lemma_fold_arm(q, w, v, whole, left, values, texts);
    }
}

proof fn lemma_pattern_all(
    lower: Lower,
    term: Term,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    texts: Seq<String>,
    kept: Seq<String>,
    r: Looked,
)
    requires
        how is Is || how is Like || how is LikeFold,
        left.says is Field,
        reads_field(lower, term, left),
        texts_of(listed_literals(values), text_views(texts)),
        text_views(kept) == text_views(texts).filter(kept_text(how is Is)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        !lists_null(values),
        forall|k: int| 0 <= k < texts.len() ==> !all_stars((#[trigger] texts[k])@),
        r matches Looked::Holds(p) && forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, term, at, v)]
            worth(w, term, at, v) ==> true_when(
                w,
                p,
                at,
                among_of(
                    w,
                    if how is Like {
                        None
                    } else {
                        Some(Case::Ascii)
                    },
                    v,
                    kept.filter(plain_one()),
                ) || kept.filter(wild_one()).len() > 0 && matched(
                    w,
                    false,
                    !(how is Like),
                    v,
                    kept.filter(wild_one()),
                ),
            ),
    ensures
        says_listed(lower, how, left, values, r),
{
    let p = match r {
        Looked::Holds(p) => p,
        Looked::Boxed { .. } => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
        lower.fits(q, w, at) && lower.merged.is_of(whole) implies !boxed_list(
        q,
        whole,
        how,
        left,
        values,
    ) && !listed_box(q, how, left, values) && true_when(
        w,
        p,
        at,
        finds_in_field(q, how, left, listed_literals(values)),
    ) by {
        let v = value_of(q, field_name(left));
        assert(worth(w, term, at, v));
        lemma_pattern_arm(q, w, v, whole, how, left, values, texts, kept);
    }
}

proof fn lemma_regex_all(
    lower: Lower,
    term: Term,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    texts: Seq<String>,
    made: Option<Predicate>,
    r: Looked,
)
    requires
        how is Regex || how is RegexFold,
        left.says is Field,
        reads_field(lower, term, left),
        texts_of(listed_literals(values), text_views(texts)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        !lists_null(values),
        !every_expression(text_views(texts)),
        r == match made {
            Some(p) => Looked::Holds(p),
            None => Looked::Boxed { constant: false },
        },
        !(texts.len() == 1 || forall|i: int|
            0 <= i < texts.len() ==> (#[trigger] texts[i])@.len() > 0) ==> made is None,
        (texts.len() == 1 || forall|i: int|
            0 <= i < texts.len() ==> (#[trigger] texts[i])@.len() > 0) ==> match made {
            None => unsaid_regex(how is RegexFold, true, text_views(texts)),
            Some(p) => !unsaid_regex(how is RegexFold, true, text_views(texts)) && forall|
                q: Asked,
                w: World,
                at: Scope,
                v: Value,
            |
                #![trigger worth(w, term, at, v), index_regex(q, how is RegexFold, v, text_views(texts))]
                q.env == w.env && q.own == w.module.tokenizers && worth(w, term, at, v)
                    && !every_expression(text_views(texts)) ==> true_when(
                    w,
                    p,
                    at,
                    index_regex(q, how is RegexFold, v, text_views(texts)),
                ),
        },
    ensures
        says_listed(lower, how, left, values, r),
{
    match made {
        None => {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
                lower.fits(q, w, at) && lower.merged.is_of(whole) implies listed_box(
                q,
                how,
                left,
                values,
            ) by {
                let v = value_of(q, field_name(left));
                lemma_regex_arm(q, w, v, whole, how, left, values, texts);
            }
        },
        Some(p) => {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
                lower.fits(q, w, at) && lower.merged.is_of(whole) implies !boxed_list(
                q,
                whole,
                how,
                left,
                values,
            ) && !listed_box(q, how, left, values) && true_when(
                w,
                p,
                at,
                finds_in_field(q, how, left, listed_literals(values)),
            ) by {
                let v = value_of(q, field_name(left));
                assert(worth(w, term, at, v));
                lemma_regex_arm(q, w, v, whole, how, left, values, texts);
            }
        },
    }
}

/// A list whose literals are of no kind the operator takes is a box.
proof fn lemma_boxed_all(
    lower: Lower,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    literals: Option<Vec<Literal>>,
    texts: Option<Vec<String>>,
)
    requires
        read_from(values, literals, texts),
        literals is None || (texts is None && !(how is In)),
    ensures
        says_listed(lower, how, left, values, Looked::Boxed { constant: false }),
{
    lemma_takes_not(how, values, literals, texts);
}

/// What `listed_of` and `texts_but_null` give is what `looked_up` is told.
#[verifier::spinoff_prover]
proof fn lemma_read_from(
    values: Seq<Expr>,
    literals: Option<Vec<Literal>>,
    texts: Option<Vec<String>>,
)
    requires
        literals matches Some(all) ==> all@.len() == values.len() && forall|i: int|
            0 <= i < all@.len() ==> listed_literals(values)[i] == (#[trigger] all@[i]).means()
                && is_sound(all@[i]) && (literal_in(values[i]) is Some || listed_null(values[i])),
        literals is None ==> texts is None && exists|i: int|
            0 <= i < values.len() && literal_in(#[trigger] values[i]) is None && !listed_null(
                values[i],
            ),
        literals matches Some(all) ==> match texts {
            Some(texts) => text_views(texts@) == patterns_in(meant(all@)) && forall|i: int|
                0 <= i < all@.len() ==> (#[trigger] all@[i]).means() is Text
                    || all@[i].means() is Null,
            None => exists|i: int|
                0 <= i < all@.len() && !((#[trigger] all@[i]).means() is Text) && !(
                all@[i].means() is Null),
        },
    ensures
        read_from(values, literals, texts),
{
    if literals is Some {
        let all = literals->0;
        assert(meant(all@) =~= listed_literals(values)) by {
            assert forall|i: int| 0 <= i < values.len() implies meant(all@)[i] == listed_literals(
                values,
            )[i] by {
                assert(listed_literals(values)[i] == all@[i].means());
            }
        }
        if texts is Some {
            assert forall|i: int| 0 <= i < listed_literals(values).len() implies (
            #[trigger] listed_literals(values)[i]) is Text || listed_literals(
                values,
            )[i] is Null by {
                assert(listed_literals(values)[i] == all@[i].means());
            }
        } else {
            let i = choose|i: int|
                0 <= i < all@.len() && !((#[trigger] all@[i]).means() is Text) && !(
                all@[i].means() is Null);
            assert(listed_literals(values)[i] == all@[i].means());
            assert(0 <= i < values.len() && !((listed_literals(values)[i]) is Text) && !(
            listed_literals(values)[i] is Null));
        }
    }
}

/// What `predicate` computes of a list of a field is what `listed_by` is told.
proof fn lemma_asked_as(
    lower: Lower,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    literals: Option<Vec<Literal>>,
    texts: Option<Vec<String>>,
    every: bool,
    falsy: bool,
)
    requires
        left.says is Field,
        read_from(values, literals, texts),
        !(how is In) ==> !lists_null(values),
        how is In ==> forall|q: Asked, w: World, at: Scope|
            #![trigger lower.fits(q, w, at)]
            lower.fits(q, w, at) ==> !anywhere(left, scaled_field(q)),
        every == match texts {
            Some(texts) => if how is Regex || how is RegexFold {
                every_expression(text_views(texts@))
            } else {
                (how is Is || how is Like || how is LikeFold) && exists|i: int|
                    0 <= i < texts@.len() && all_stars((#[trigger] texts@[i])@)
            },
            None => false,
        },
        falsy == match how {
            How::In | How::InFold => false,
            How::Is | How::LikeFold | How::Like => !lists_null(values) && (texts matches Some(texts)
                && forall|i: int|
                0 <= i < texts@.len() ==> all_stars((#[trigger] texts@[i])@) || how is Like
                    && exact(texts@[i]@)),
            How::Regex => every || one_text_alone(how, values),
            How::RegexFold => every,
        },
    ensures
        asked_as(lower, how, left, values, texts, every, falsy),
{
    lemma_read(values, literals, texts);
    if every {
        assert forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
            lower.fits(q, w, at) && lower.merged.is_of(whole) implies !boxed_list(
            q,
            whole,
            how,
            left,
            values,
        ) && !listed_box(q, how, left, values) && finds_in_field(
            q,
            how,
            left,
            listed_literals(values),
        ) == there(value_of(q, field_name(left))) by {
            lemma_every_value(q, whole, how, left, values, texts->0@);
        }
    }
    if takes(how, values) && !(how is In) && !(how is InFold) {
        lemma_falsy(how, values, literals, texts);
        lemma_false_of_null(how, listed_literals(values), texts->0@);
        assert(falsy == false_of_null(how, listed_literals(values)));
    }
}

/// `false_of_null` of a list of texts, said of the texts.
proof fn lemma_false_of_null(how: How, among: Seq<Written>, texts: Seq<String>)
    requires
        how is Is || how is Like || how is LikeFold || how is Regex || how is RegexFold,
        among.len() == texts.len(),
        patterns_in(among) == text_views(texts),
        forall|i: int| 0 <= i < among.len() ==> (#[trigger] among[i]) == Written::Text(texts[i]@),
    ensures
        false_of_null(how, among) == match how {
            How::Regex => every_expression(text_views(texts)) || texts.len() == 1 && one_text_in(
                texts[0]@,
            ) is Some,
            How::RegexFold => every_expression(text_views(texts)),
            _ => forall|i: int|
                0 <= i < texts.len() ==> all_stars((#[trigger] texts[i])@) || how is Like && exact(
                    texts[i]@,
                ),
        },
{
    match how {
        How::Regex => {
            if among.len() == 1 {
                assert(among[0] == Written::Text(texts[0]@));
            }
        },
        How::RegexFold => {},
        _ => {
            let said = forall|i: int|
                0 <= i < texts.len() ==> all_stars((#[trigger] texts[i])@) || how is Like && exact(
                    texts[i]@,
                );
            if false_of_null(how, among) {
                assert forall|i: int| 0 <= i < texts.len() implies all_stars((#[trigger] texts[i])@)
                    || how is Like && exact(texts[i]@) by {
                    assert(among[i] == Written::Text(texts[i]@));
                }
            }
            if said {
                assert forall|i: int| 0 <= i < among.len() implies (
                #[trigger] among[i] matches Written::Text(p) && (all_stars(p) || how is Like
                    && exact(p))) by {
                    assert(all_stars(texts[i]@) || how is Like && exact(texts[i]@));
                }
            }
        },
    }
}

/// A list of every value is no box, and finds where there is one.
proof fn lemma_every_value(
    q: Asked,
    whole: Expr,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    texts: Seq<String>,
)
    requires
        left.says is Field,
        how is Regex || how is RegexFold || how is Is || how is Like || how is LikeFold,
        !lists_null(values),
        texts_of(listed_literals(values), text_views(texts)),
        forall|i: int|
            0 <= i < values.len() ==> literal_in(#[trigger] values[i]) is Some || listed_null(
                values[i],
            ),
        if how is Regex || how is RegexFold {
            every_expression(text_views(texts))
        } else {
            exists|i: int| 0 <= i < texts.len() && all_stars((#[trigger] texts[i])@)
        },
    ensures
        !boxed_list(q, whole, how, left, values),
        !listed_box(q, how, left, values),
        finds_in_field(q, how, left, listed_literals(values)) == there(
            value_of(q, field_name(left)),
        ),
{
    let among = listed_literals(values);
    let views = text_views(texts);
    let v = value_of(q, field_name(left));
    lemma_takes_texts(how, values, texts);
    lemma_texts_kept(among, views);
    assert(bare(q, left) == left);
    assert(views == patterns_in(among));
    if how is Regex || how is RegexFold {
    } else {
        let k = choose|k: int| 0 <= k < texts.len() && all_stars((#[trigger] texts[k])@);
        let stars = |t: Seq<char>| all_stars(t);
        assert(stars(views[k]));
        lemma_among_texts(among, views, stars);
        let i = choose|i: int|
            0 <= i < among.len() && (#[trigger] among[i]) is Text && stars(among[i]->Text_0);
        let t = among[i]->Text_0;
        assert(t[0] == '*');
        assert(t.contains('*'));
        assert(has_wildcard(t));
        assert(index_one(q, how, v, among[i]) == there(v));
        if !there(v) {
            assert(v is Missing || v == Value::List(Seq::empty()));
            assert forall|j: int| 0 <= j < among.len() implies !index_one(
                q,
                how,
                v,
                #[trigger] among[j],
            ) by {
                lemma_none_of(q, how, v, among[j]);
            }
        }
    }
}

/// Only `null` is written as `null`.
proof fn lemma_written_null(x: Expr)
    requires
        literal_in(x) == Some(Written::Null),
    ensures
        x.says is Null,
    decreases x,
{
    if let Says::Signed { of, .. } = x.says {
        assert(literal_in(*of) matches Some(w) ==> w is Int || w is Real || true);
    }
}

/// Whether a list is false of a missing value is what `predicate` computes.
proof fn lemma_falsy(
    how: How,
    values: Seq<Expr>,
    literals: Option<Vec<Literal>>,
    texts: Option<Vec<String>>,
)
    requires
        read_from(values, literals, texts),
        takes(how, values),
        !lists_null(values),
        how is Is || how is Like || how is LikeFold || how is Regex || how is RegexFold,
    ensures
        texts is Some,
        texts matches Some(texts) && {
            let among = listed_literals(values);
            &&& among.len() == values.len()
            &&& patterns_in(among) == text_views(texts@)
            &&& patterns_in(among).len() == among.len()
            &&& forall|i: int|
                0 <= i < among.len() ==> (#[trigger] among[i]) == Written::Text(texts@[i]@)
        },
{
    let among = listed_literals(values);
    assert forall|i: int| 0 <= i < values.len() implies (literal_in(
        #[trigger] values[i],
    ) matches Some(Written::Text(_))) by {
        assert(!listed_null(values[i]));
        if literal_in(values[i]) == Some(Written::Null) {
            lemma_written_null(values[i]);
        }
    }
    assert forall|i: int| 0 <= i < among.len() implies (#[trigger] among[i]) is Text by {
        assert(literal_in(values[i]) matches Some(Written::Text(_)));
    }
    if literals is None {
        let i = choose|i: int|
            0 <= i < values.len() && literal_in(#[trigger] values[i]) is None && !listed_null(
                values[i],
            );
        assert(literal_in(values[i]) is Some);
    }
    if texts is None {
        let i = choose|i: int|
            0 <= i < values.len() && !((#[trigger] listed_literals(values)[i]) is Text) && !(
            listed_literals(values)[i] is Null);
        assert(among[i] is Text);
    }
    let all = texts->0@;
    let keep = |of: Written| of is Text;
    assert forall|i: int| 0 <= i < among.len() implies keep(#[trigger] among[i]) by {}
    lemma_keeps_all(among, keep);
    assert(patterns_in(among) =~= among.map_values(|of: Written| of->Text_0)) by {
        assert((|of: Written| of is Text) =~= keep);
    }
    assert forall|i: int| 0 <= i < among.len() implies (#[trigger] among[i]) == Written::Text(
        all[i]@,
    ) by {
        assert(text_views(all) == patterns_in(among));
        assert(patterns_in(among).len() == among.len());
        assert(text_views(all).len() == all.len());
        assert(text_views(all)[i] == all[i]@);
        assert(patterns_in(among)[i] == among[i]->Text_0);
    }
}

/// A list of nothing but `null` under `in` has no answer.
pub(super) proof fn lemma_of_nothing(q: Asked, whole: Expr, node: Expr)
    requires
        node.says matches Says::Among { of, how, values, .. } && how is In && lists_null(values@)
            && forall|i: int|
            0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]) && !anywhere(
                *of,
                scaled_field(q),
            ),
    ensures
        meaning::conditions::answer(q, whole, node) is None,
{
    let (how, values) = match node.says {
        Says::Among { how, values, .. } => (how, values),
        _ => arbitrary(),
    };
    let among = listed_literals(values@);
    assert(takes(how, values@));
    assert forall|i: int| 0 <= i < among.len() implies (#[trigger] among[i]) is Null by {
        assert(listed_null(values@[i]));
    }
    assert(meaning::conditions::answer(q, whole, node) == meaning::conditions::listing(
        q,
        whole,
        node,
    ));
}

/// A field under a `+` or a `string()` is read where its side is.
proof fn lemma_bare_scaled(q: Asked, of: Expr)
    requires
        bare(q, of).says is Field,
    ensures
        anywhere(of, scaled_field(q)) == anywhere(bare(q, of), scaled_field(q)),
    decreases of,
{
    lemma_parts_smaller(of);
    reveal_with_fuel(anywhere, 2);
    let test = scaled_field(q);
    match of.says {
        Says::Signed { minus, of: a } => {
            assert(parts_of(of) =~= seq![*a]);
            assert(!test(of));
            if !minus {
                assert(bare(q, of) == bare(q, *a));
                lemma_bare_scaled(q, *a);
                if anywhere(*a, test) {
                    assert(parts_of(of)[0] == *a);
                    assert(anywhere(parts_of(of)[0], test));
                }
                if anywhere(of, test) {
                    let i = choose|i: int|
                        0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], test);
                    assert(i == 0);
                }
                assert(anywhere(of, test) == anywhere(*a, test));
            } else {
                assert(bare(q, of) == of);
                assert(false);
            }
        },
        Says::Call { name, args, .. } => {
            assert(!test(of));
            if name@ == "string"@ && args@.len() == 1 && type_in(q, args@[0]) is Text {
                assert(bare(q, of) == bare(q, args@[0]));
                assert(parts_of(of) =~= seq![args@[0]]);
                lemma_bare_scaled(q, args@[0]);
                if anywhere(args@[0], test) {
                    assert(parts_of(of)[0] == args@[0]);
                    assert(anywhere(parts_of(of)[0], test));
                }
                if anywhere(of, test) {
                    let i = choose|i: int|
                        0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], test);
                    assert(i == 0);
                }
                assert(anywhere(of, test) == anywhere(args@[0], test));
            } else {
                assert(bare(q, of) == of);
                assert(false);
            }
        },
        _ => {
            assert(bare(q, of) == of);
        },
    }
}

/// A list of what the index rounds, or Java works out otherwise, is a box under `in`.
proof fn lemma_scaled_listed(q: Asked, whole: Expr, node: Expr)
    requires
        node.says matches Says::Among { of, how, .. } && how is In && anywhere(
            *of,
            scaled_field(q),
        ),
    ensures
        node.says matches Says::Among { negated, how, .. } && meaning::conditions::answer(
            q,
            whole,
            node,
        ) == Some(asked(q, text_of_how(how), node.at) != negated),
{
    assert(meaning::conditions::answer(q, whole, node) == meaning::conditions::listing(
        q,
        whole,
        node,
    ));
}

/// A field asked of the index, also as `+f` and `string(f)`, answers as a list of
/// it does.
proof fn lemma_field_listing(q: Asked, whole: Expr, node: Expr, left: Expr)
    requires
        node.says matches Says::Among { of, how, values, .. } && left == bare(q, *of) && !(how is In
            && lists_null(values@) && forall|i: int|
            0 <= i < values@.len() ==> listed_null(#[trigger] values@[i])),
        left.says is Field,
    ensures
        node.says matches Says::Among { of, negated, how, values } && meaning::conditions::answer(
            q,
            whole,
            node,
        ) == field_answer(q, whole, node.at, how, left, values@, negated),
{
    let (of, negated, how, values) = match node.says {
        Says::Among { of, negated, how, values } => (of, negated, how, values),
        _ => arbitrary(),
    };
    assert(bare(q, left) == left);
    lemma_bare_scaled(q, *of);
    assert(boxed_list(q, whole, how, *of, values@) == boxed_list(q, whole, how, left, values@));
    assert(listed_box(q, how, *of, values@) == listed_box(q, how, left, values@));
    assert(!ored_box(q, whole, how, *of, values@));
    assert(finds(q, how, *of, listed_literals(values@)) == finds_in_field(
        q,
        how,
        left,
        listed_literals(values@),
    ));
    lemma_stripped(q, *of);
    if !mapped_in(q, *of) {
        let none = Seq::new(reads(*of).len(), |i: int| Value::Missing);
        assert(stops(q, *of, none, false));
        assert(computed(q, *of, none) is Missing);
        assert(constant(q, *of) is Missing);
    }
    assert(meaning::conditions::answer(q, whole, node) == meaning::conditions::listing(
        q,
        whole,
        node,
    ));
}

/// What is asked as a field reads that field alone, and a script stops on it
/// where no index has it.
proof fn lemma_stripped(q: Asked, of: Expr)
    requires
        bare(q, of).says is Field,
    ensures
        mapped_in(q, of) == (is_mapped(q, field_name(bare(q, of))) || !field_optional(bare(q, of))),
        !meaning::conditions::is_condition(of),
        literal_in(of) is None,
        !(of.says is Null),
        names_a_field(of),
        !mapped_in(q, of) ==> forall|picks: Seq<Value>| #[trigger] stops(q, of, picks, false),
    decreases of,
{
    hide(worked);
    hide(run_made);
    let parts = parts_of(of);
    match of.says {
        Says::Field { name, optional } => {
            assert(parts.len() == 0);
            assert(!mapped_in(q, of) ==> !is_mapped(q, name@) && optional);
            if !mapped_in(q, of) {
                assert forall|picks: Seq<Value>| #[trigger] stops(q, of, picks, false) by {
                    assert(literal_in(of) is None);
                    assert(!there(value_of(q, name@)));
                }
            }
        },
        Says::Signed { minus, of: x } => {
            assert(!minus);
            lemma_stripped(q, *x);
            assert(parts =~= seq![*x]);
            assert(parts[0] == *x);
            assert(mapped_in(q, of) == mapped_in(q, *x));
            assert(literal_in(of) is None);
            if !mapped_in(q, of) {
                assert forall|picks: Seq<Value>| #[trigger] stops(q, of, picks, false) by {
                    assert(stops(q, *x, picks, false));
                }
            }
        },
        Says::Call { name, args, .. } => {
            assert(name@ == "string"@ && args@.len() == 1);
            let x = args@[0];
            lemma_stripped(q, x);
            assert(parts == args@);
            assert(mapped_in(q, of) == mapped_in(q, x)) by {
                assert(parts[0] == x);
            }
            lemma_string_is_no_predicate(name@);
            assert(names_a_field(of)) by {
                lemma_names_one(args@);
            }
            if !mapped_in(q, of) {
                assert forall|picks: Seq<Value>| #[trigger] stops(q, of, picks, false) by {
                    lemma_string_stops(q, of, picks);
                }
            }
        },
        _ => {
            assert(false);
        },
    }
}

proof fn lemma_string_is_no_predicate(name: Seq<char>)
    requires
        name == "string"@,
    ensures
        !meaning::conditions::is_predicate(name),
{
    reveal_strlit("string");
    reveal_strlit("startsWith");
    reveal_strlit("endsWith");
    reveal_strlit("stringContains");
    reveal_strlit("cidrMatch");
}

proof fn lemma_names_one(of: Seq<Expr>)
    requires
        of.len() == 1,
        names_a_field(of[0]),
    ensures
        some_names(of),
{
    reveal_with_fuel(some_names, 2);
}

/// `string()` of what stops a script stops it.
proof fn lemma_string_stops(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        of.says matches Says::Call { name, args, .. } && name@ == "string"@ && args@.len() == 1
            && forall|p: Seq<Value>| #[trigger] stops(q, args@[0], p, false),
    ensures
        stops(q, of, picks, false),
{
    hide(worked);
    hide(run_made);
    let (name, args) = match of.says {
        Says::Call { name, args, .. } => (name, args),
        _ => arbitrary(),
    };
    assert(args@.drop_last() =~= Seq::<Expr>::empty());
    assert(args@.last() == args@[0]);
    assert(places_from(name@, args@.len()) >= 1);
    reveal_with_fuel(some_argument_stops, 2);
    reveal_with_fuel(all_reads, 2);
    assert(args@.drop_last() =~= Seq::<Expr>::empty());
    assert(all_reads(args@.drop_last()).len() == 0);
    assert(args@.last() == args@[0]);
    assert(literal_in(of) is None);
    assert(stops(q, args@.last(), picks.skip(0), false));
    assert(some_argument_stops(q, args@, picks, false, places_from(name@, args@.len())));
}

/// What a list of a field answers, before `not` turns it.
spec fn unturned(q: Asked, how: How, left: Expr, values: Seq<Expr>) -> Option<bool> {
    let among = listed_literals(values);
    if is_mapped(q, field_name(left)) || !field_optional(left) {
        Some(finds_in_field(q, how, left, among))
    } else if false_of_null(how, among) {
        Some(false)
    } else {
        None
    }
}

/// What a list of a field answers.
spec fn field_answer(
    q: Asked,
    whole: Expr,
    asking: ByteSpan,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    negate: bool,
) -> Option<bool> {
    if boxed_list(q, whole, how, left, values) || listed_box(q, how, left, values) {
        Some(asked(q, text_of_how(how), asking) != negate)
    } else {
        turned_answer(unturned(q, how, left, values), negate)
    }
}

/// One field read is the one optional field, where it is one.
proof fn lemma_one_field_read(before: Seq<String>, after: Seq<String>, left: Expr)
    requires
        left.says is Field,
        before.len() == 0,
        views(after) == all_optional(views(before), reads(left)),
    ensures
        after.len() == if field_optional(left) {
            1nat
        } else {
            0nat
        },
        field_optional(left) ==> after[0]@ == field_name(left),
        some_sure(reads(left)) == !field_optional(left),
{
    let fields = reads(left);
    let name = field_name(left);
    let optional = field_optional(left);
    assert(fields =~= seq![(name, optional)]);
    assert(views(before) =~= Seq::<Seq<char>>::empty());
    reveal_with_fuel(all_optional, 3);
    assert(fields.drop_first() =~= Seq::<(Seq<char>, bool)>::empty());
    assert(fields.drop_last() =~= Seq::<(Seq<char>, bool)>::empty());
    assert(views(after).len() == after.len());
    if optional {
        assert(views(after)[0] == after[0]@);
    }
    if !optional {
        assert(!fields[0].1);
    }
}

/// A field no index has holds nothing, and a list that is no box finds nothing
/// there.
proof fn lemma_nothing_found(q: Asked, how: How, left: Expr, values: Seq<Expr>)
    requires
        left.says is Field,
        !is_mapped(q, field_name(left)),
        !listed_box(q, how, left, values),
    ensures
        !finds_in_field(q, how, left, listed_literals(values)),
{
    let among = listed_literals(values);
    let v = value_of(q, field_name(left));
    assert(!there(v));
    assert(v is Missing || v == Value::List(Seq::empty()));
    assert(bare(q, left) == left);
    if how is Regex || how is RegexFold {
        let keep = |x: Written| !written_minus(x);
        let text = |x: Written| x is Text;
        let kept = among.filter(keep);
        lemma_filter_swap(among, keep, text);
        assert forall|i: int| 0 <= i < among.filter(text).len() implies keep(
            #[trigger] among.filter(text)[i],
        ) by {
            among.lemma_filter_pred(text, i);
        }
        lemma_keeps_all(among.filter(text), keep);
        assert(patterns_in(kept) =~= patterns_in(among)) by {
            assert((|of: Written| of is Text) =~= text);
        }
        lemma_no_expression(q, how is RegexFold, v, patterns_in(among));
    } else {
        let own = if how is In {
            among.map_values(
                |x: Written| indexed_as(field_kind(q, field_name(left), type_in(q, left)), x),
            )
        } else {
            among
        };
        let left_of = own.filter(|x: Written| !written_minus(x));
        assert forall|i: int| 0 <= i < left_of.len() implies !index_one(
            q,
            how,
            v,
            #[trigger] left_of[i],
        ) by {
            lemma_none_of(q, how, v, left_of[i]);
        }
    }
}

/// Nothing is found where there is no value.
proof fn lemma_none_of(q: Asked, how: How, v: Value, of: Written)
    requires
        v is Missing || v == Value::List(Seq::empty()),
    ensures
        !index_one(q, how, v, of),
{
    assert forall|case: Case, values: Seq<Value>| #[trigger]
        one_meets(q.env, q.own, means::Op::Eq, case, v, values) implies false by {
        lemma_no_value_meets(q.env, q.own, case, v, values);
    }
}

proof fn lemma_no_value_meets(
    e: Env,
    own: Map<Seq<char>, Seq<char>>,
    case: Case,
    v: Value,
    values: Seq<Value>,
)
    requires
        v is Missing || v == Value::List(Seq::empty()),
    ensures
        !one_meets(e, own, means::Op::Eq, case, v, values),
{
}

/// No expression finds anything where there is no value.
proof fn lemma_no_expression(q: Asked, folded: bool, v: Value, patterns: Seq<Seq<char>>)
    requires
        v is Missing || v == Value::List(Seq::empty()),
        every_expression(patterns) || !empty_beside(patterns),
    ensures
        !index_regex(q, folded, v, patterns),
{
    assert forall|case: Case, values: Seq<Value>| #[trigger]
        one_meets(q.env, q.own, means::Op::Eq, case, v, values) implies false by {
        lemma_no_value_meets(q.env, q.own, case, v, values);
    }
}

/// What a list of a field holds, and where it has an answer, answers it.
proof fn lemma_listed_end(
    lower: Lower,
    held: Predicate,
    kept: Cond,
    r: Cond,
    how: How,
    left: Expr,
    values: Seq<Expr>,
    negate: bool,
    falsy: bool,
)
    requires
        left.says is Field,
        takes(how, values) ==> falsy == false_of_null(how, listed_literals(values)),
        says_listed(lower, how, left, values, Looked::Holds(held)),
        kept.holds == held,
        kept.safe,
        kept.has is Some <==> !falsy && field_optional(left),
        kept.has matches Some(has) ==> forall|q: Asked, w: World, at: Scope|
            #![trigger lower.fits(q, w, at)]
            lower.fits(q, w, at) ==> true_when(w, has, at, is_mapped(q, field_name(left))),
        forall|w: World, at: Scope, a: Option<bool>| #[trigger]
            answers(w, kept, at, a) ==> answers(w, r, at, turned_answer(a, negate)),
    ensures
        forall|q: Asked, w: World, at: Scope, whole: Expr|
            #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
            lower.fits(q, w, at) && lower.merged.is_of(whole) ==> answers(
                w,
                r,
                at,
                field_answer(q, whole, lower.asking, how, left, values, negate),
            ),
{
    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
        #![trigger lower.fits(q, w, at), lower.merged.is_of(whole)]
        lower.fits(q, w, at) && lower.merged.is_of(whole) implies answers(
        w,
        r,
        at,
        field_answer(q, whole, lower.asking, how, left, values, negate),
    ) by {
        assert(!boxed_list(q, whole, how, left, values) && !listed_box(q, how, left, values));
        assert(takes(how, values));
        if !is_mapped(q, field_name(left)) {
            lemma_nothing_found(q, how, left, values);
        }
        assert(answers(w, kept, at, unturned(q, how, left, values)));
    }
}

/// `present` of what a term gives tells whether that is a value.
proof fn lemma_there_present(w: World, r: Predicate, of: Term, at: Scope, v: Value)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        worth(w, of, at, v),
    ensures
        true_when(w, r, at, there(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        there(v),
    ) by {
        lemma_present_tells(w, p->Present_0, at, v);
    }
}

/// What `looked_up` is told of the literals of a list.
spec fn read_from(
    values: Seq<Expr>,
    literals: Option<Vec<Literal>>,
    texts: Option<Vec<String>>,
) -> bool {
    &&& literals matches Some(all) ==> all@.len() == values.len() && meant(all@) == listed_literals(
        values,
    ) && forall|i: int|
        0 <= i < values.len() ==> is_sound(#[trigger] all@[i]) && (literal_in(values[i]) is Some
            || listed_null(values[i]))
    &&& literals is None ==> texts is None && exists|i: int|
        0 <= i < values.len() && literal_in(#[trigger] values[i]) is None && !listed_null(values[i])
    &&& texts matches Some(texts) ==> texts_of(listed_literals(values), text_views(texts@))
    &&& texts is None && literals is Some ==> exists|i: int|
        0 <= i < values.len() && !((#[trigger] listed_literals(values)[i]) is Text) && !(
        listed_literals(values)[i] is Null)
}

} // verus!

#[verus_verify]
impl Lower<'_> {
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
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    pub(super) fn predicate(
        &mut self,
        left: &Expr,
        negate: bool,
        how: How,
        values: &[Expr],
    ) -> Cond {
        proof_decl! { let ghost (of, start) = (*left, *self); }
        // What reads a `scaled_float` under `in`, of which the index rounds each number, or
        // what Java works out otherwise.
        let scaled_any = self.reads_scaled(left);
        let scaled_in = matches!(how, How::In) && scaled_any;
        // The index is asked about a field, also where the query writes `+f` or
        // `string(f)` of text.
        let field = self.listed_field(left);
        let left = match field {
            Some(field) => field,
            None => left,
        };
        proof_decl! { let ghost asked_of = *left; }
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies if asked_of.says is Field {
                    asked_of == bare(q, of)
                } else {
                    asked_of == of && !(bare(q, of).says is Field)
                } by {}
        }
        if scaled_in {
            let r = self.boxed_list(left, negate, how, values, false);
            proof! {
                assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                    (node.says matches Says::Among { of: o, negated, how: h, values: v } && *o == of
                        && negated == negate && h == how && v@ == values@)
                        && node.at == old(self).asking && old(self).fits(q, w, at)
                        && old(self).merged.is_of(whole)
                        implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                    assert(anywhere(of, scaled_field(q)));
                    lemma_scaled_listed(q, whole, node);
                }
            }
            return r;
        }
        let script = !is_field(left);
        let literals = listed_of(values);
        let texts = match &literals {
            Some(all) => texts_but_null(all.as_slice()),
            None => None,
        };
        proof! {
            lemma_read_from(values@, literals, texts);
        }
        let null = any_null(values);
        if null {
            // Elasticsearch takes `null` among the values of `in`, and among
            // those of `:` and `in~` beside a computed text. Else the query fails.
            let text = matches!(how, How::Is | How::InFold) && script && !is_condition(left);
            if !matches!(how, How::In) && !text {
                let r = self.boxed_list(left, negate, how, values, false);
                proof! {
                    assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                        #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                        (node.says matches Says::Among { of: o, negated, how: h, values: v } && *o == of
                            && negated == negate && h == how && v@ == values@)
                            && node.at == old(self).asking && old(self).fits(q, w, at)
                            && old(self).merged.is_of(whole)
                            implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                        assert(lists_null(values@));
                        assert(boxed_list(q, whole, how, of, values@));
                        assert(meaning::conditions::answer(q, whole, node) == meaning::conditions::listing(q, whole, node));
                    }
                }
                return r;
            }
            if all_null(values) {
                self.s.leave_out(left.at, "nothing is equal to `null`");
                proof_decl! { let ghost before = *self; }
                let r = self.of_nothing(left, negate, how);
                proof! {
                    if !(how is In) {
                        assert forall|q: Asked, w: World, at: Scope|
                            #![trigger old(self).fits(q, w, at)]
                            old(self).fits(q, w, at) implies asked_of == of by {}
                    }
                    if how is In {
                        assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                            #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                            (node.says matches Says::Among { of: o, negated, how: h, values: v } && *o == of
                                && negated == negate && h == how && v@ == values@)
                                && node.at == old(self).asking && old(self).fits(q, w, at)
                                && old(self).merged.is_of(whole)
                                implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                            assert(start.fits(q, w, at));
                            lemma_of_nothing(q, whole, node);
                            assert(answers(w, r, at, None));
                        }
                    }
                }
                return r;
            }
        }
        // It has a value, whichever. The index is asked for each pattern of a list,
        // and so is a constant but by `like`.
        let any = !script || reads_a_field(left) || matches!(how, How::Like);
        let every = of_every_value(how, any, texts.as_ref());
        // Whether it is false of a value that is missing, and else has no answer.
        let falsy = match how {
            How::In | How::InFold => false,
            How::Is | How::LikeFold | How::Like => {
                let settled = match &texts {
                    Some(texts) => each_settled(texts.as_slice(), matches!(how, How::Like)),
                    None => false,
                };
                !null && settled
            }
            How::Regex => every || is_one_text(how, values),
            How::RegexFold => every,
        };
        if matches!(left.says, Says::Field { .. }) {
            proof! {
                assert(!script);
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger old(self).fits(q, w, at)]
                    how is In && old(self).fits(q, w, at) implies !anywhere(asked_of, scaled_field(q)) by {
                    assert(start.fits(q, w, at));
                    assert(!scaled_any);
                    lemma_bare_scaled(q, of);
                }
                lemma_asked_as(*old(self), how, asked_of, values@, literals, texts, every, falsy);
            }
            let r = self.listed_by(left, negate, how, values, literals, texts, every, falsy);
            proof! {
                assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                    (node.says matches Says::Among { of: o, negated, how: h, values: v } && *o == of
                        && negated == negate && h == how && v@ == values@)
                        && node.at == old(self).asking && old(self).fits(q, w, at)
                        && old(self).merged.is_of(whole)
                        implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                    assert(asked_of == bare(q, of));
                    lemma_field_listing(q, whole, node, asked_of);
                }
            }
            r
        } else {
            proof! {
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies asked_of == of by {}
            }
            let r = self.listed_computed(left, negate, how, values, literals, texts, every, falsy);
            proof! {
                assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                    #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                    (node.says matches Says::Among { of: o, negated, how: h, values: v } && *o == of
                        && negated == negate && h == how && v@ == values@)
                        && node.at == old(self).asking && old(self).fits(q, w, at)
                        && old(self).merged.is_of(whole)
                        implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                    assert(asked_of == of);
                }
            }
            r
        }
    }

    /// A list that a box says.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            !constant ==> forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    turned_answer(Some(asked(q, text_of_how(how), old(self).asking)), negate),
                ),
    )]
    fn boxed_list(
        &mut self,
        left: &Expr,
        negate: bool,
        how: How,
        values: &[Expr],
        constant: bool,
    ) -> Cond {
        self.start(false);
        // What they read is not in the box: this notes each column that the event has.
        self.value(left);
        proof_decl! { let ghost read = *self; }
        let holds = self.boxed_lookup(how, values);
        proof_decl! { let ghost (said, box_holds) = (*self, holds); }
        let mut of = self.answered(holds, constant);
        proof! {
            if !constant {
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies answers(w, of, at, Some(asked(q, text_of_how(how), old(self).asking))) by {
                    assert(read.fits(q, w, at));
                    assert(true_when(w, box_holds, at, asked(q, text_of_how(how), old(self).asking)));
                }
            }
        }
        if constant {
            let null = any_null(values);
            of = self.of_constants(of, &[left], null);
        }
        Self::turned(of, negate)
    }

    /// A list of nothing but `null`: `in` is neither true nor false of it, and
    /// `not in` too, and so is each of what reads no field.
    #[verus_spec(r =>
        requires
            how is In || how is Is || how is InFold,
            !(how is In) ==> !(left.says is Field),
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            how is In ==> forall|w: World, at: Scope| #[trigger] answers(w, r, at, None),
            !(how is In) ==> forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Among { of, how: h, values, .. } && *of == *left && h == how
                    && forall|i: int|
                    0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]))
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    fn of_nothing(&mut self, left: &Expr, negate: bool, how: How) -> Cond {
        if matches!(how, How::In) {
            Cond::none()
        } else {
            self.of_computed_nothing(left, negate)
        }
    }

    /// The same of `:` and `in~` beside a computed text.
    // unproved(pending #5241): as `listed_computed`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            !(left.says is Field),
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Among { of, how, values, .. } && *of == *left && (how is Is
                    || how is InFold) && forall|i: int|
                    0 <= i < values@.len() ==> listed_null(#[trigger] values@[i]))
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    fn of_computed_nothing(&mut self, left: &Expr, negate: bool) -> Cond {
        if !reads_a_field(left) {
            Cond::none()
        } else if !reads_a_sure_field(left) {
            self.start(true);
            self.value(left);
            let of = self.answered(Predicate::literal(Truth::False), true);
            Self::turned(of, negate)
        } else {
            Self::turned(Cond::sure(Predicate::literal(Truth::False)), negate)
        }
    }

    /// A list asked of a value. `every`: it is of every value. `falsy`: it is
    /// false of a missing one, and else has no answer.
    #[verus_spec(r =>
        requires
            read_from(values@, literals, texts),
            left.says is Field ==> asked_as(*old(self), how, *left, values@, texts, every, falsy),
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            left.says is Field ==> forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole) ==> answers(
                    w,
                    r,
                    at,
                    field_answer(q, whole, old(self).asking, how, *left, values@, negate),
                ),
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "what `predicate` found of the list"
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn listed_by(
        &mut self,
        left: &Expr,
        negate: bool,
        how: How,
        values: &[Expr],
        literals: Option<Vec<Literal>>,
        texts: Option<Vec<String>>,
        every: bool,
        falsy: bool,
    ) -> Cond {
        let script = !is_field(left);
        self.start(script);
        proof_decl! { let ghost start = *self; }
        let holds = if every {
            let value = self.value(left).term;
            proof_decl! { let ghost term = value; }
            let there_is = Predicate::present(value);
            proof! {
                if left.says is Field {
                    assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                        #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                        old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies
                            !boxed_list(q, whole, how, *left, values@)
                            && !listed_box(q, how, *left, values@) && true_when(
                            w,
                            there_is,
                            at,
                            finds_in_field(q, how, *left, listed_literals(values@)),
                        ) by {
                        assert(start.fits(q, w, at));
                        let v = value_of(q, field_name(*left));
                        assert(worth(w, term, at, v));
                        lemma_there_present(w, there_is, term, at, v);
                    }
                    assert(says_listed(*old(self), how, *left, values@, Looked::Holds(there_is)));
                }
            }
            there_is
        } else {
            proof! {
                if left.says is Field && how is In {
                    assert forall|q: Asked, w: World, at: Scope|
                        #![trigger self.fits(q, w, at)]
                        self.fits(q, w, at) implies !anywhere(*left, scaled_field(q)) by {
                        assert(old(self).fits(q, w, at));
                    }
                }
            }
            match self.looked_up(left, how, values, literals, texts) {
                Looked::Holds(holds) => {
                    proof! {
                        if left.says is Field {
                            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                                #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                                old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies
                                    !boxed_list(q, whole, how, *left, values@)
                                    && !listed_box(q, how, *left, values@) && true_when(
                                    w,
                                    holds,
                                    at,
                                    finds_in_field(q, how, *left, listed_literals(values@)),
                                ) by {
                                assert(start.fits(q, w, at));
                                assert(start.merged.is_of(whole));
                            }
                            assert(says_listed(*old(self), how, *left, values@, Looked::Holds(holds)));
                        }
                    }
                    holds
                }
                Looked::Boxed { constant } => {
                    proof_decl! { let ghost before = *self; }
                    let r = self.boxed_list(left, negate, how, values, constant);
                    proof! {
                        if left.says is Field {
                            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                                #![trigger old(self).fits(q, w, at), old(self).merged.is_of(whole)]
                                old(self).fits(q, w, at) && old(self).merged.is_of(whole) implies answers(
                                    w,
                                    r,
                                    at,
                                    field_answer(q, whole, old(self).asking, how, *left, values@, negate),
                                ) by {
                                assert(start.fits(q, w, at));
                                assert(start.merged.is_of(whole));
                                assert(before.fits(q, w, at));
                            }
                        }
                    }
                    return r;
                }
            }
        };
        proof_decl! { let ghost (read, held) = (*self, holds); }
        proof! {
            if left.says is Field {
                lemma_one_field_read(start.reads.optional@, read.reads.optional@, *left);
            }
        }
        let mut of = self.answered(holds, !falsy);
        proof_decl! { let ghost answered = of; }
        proof! {
            if left.says is Field {
                if answered.has is Some {
                    assert(read.reads.optional@.len() == 1);
                    assert(read.reads.optional@[0]@ == field_name(*left));
                    assert forall|q: Asked, w: World, at: Scope|
                        #![trigger old(self).fits(q, w, at)]
                        old(self).fits(q, w, at) implies true_when(
                        w,
                        answered.has->0,
                        at,
                        is_mapped(q, field_name(*left)),
                    ) by {
                        assert(read.fits(q, w, at));
                        assert(any_mapped(q, read.reads.optional@) == is_mapped(q, field_name(*left)));
                    }
                }
            }
        }
        if !falsy {
            let null = any_null(values);
            let one = [left];
            proof! {
                if left.says is Field {
                    assert(names_a_field(*left));
                    assert(one@[0] == left);
                    assert(one_names(one@));
                }
            }
            of = self.of_constants(of, one.as_slice(), null);
        }
        proof_decl! { let ghost kept = of; }
        let r = Self::turned(of, negate);
        proof! {
            if left.says is Field {
                assert(kept == answered);
                lemma_listed_end(*old(self), held, kept, r, how, *left, values@, negate, falsy);
            }
        }
        r
    }

    /// The same beside what a script computes.
    // unproved(pending #5241): `listed_by` of what is no field. It needs
    // `looked_up` of a script, and of `in~` and a text without a wildcard that
    // `Case::Simple` is Java's "of every letter", which it is not for `İ` and `ı`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            !(left.says is Field),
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
    #[expect(
        clippy::too_many_arguments,
        reason = "what `predicate` found of the list"
    )]
    fn listed_computed(
        &mut self,
        left: &Expr,
        negate: bool,
        how: How,
        values: &[Expr],
        literals: Option<Vec<Literal>>,
        texts: Option<Vec<String>>,
        every: bool,
        falsy: bool,
    ) -> Cond {
        self.listed_by(left, negate, how, values, literals, texts, every, falsy)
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
    #[verus_spec(r =>
        requires
            read_from(values@, literals, texts),
            left.says is Field ==> asks_field(how, values@, texts),
            left.says is Field && how is In ==> forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> !anywhere(*left, scaled_field(q)),
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            left.says is Field && old(self).reads.script is None ==> {
                &&& final(self).reads.script is None
                &&& views(final(self).reads.optional@) == all_optional(
                    views(old(self).reads.optional@),
                    reads(*left),
                )
                &&& final(self).reads.sure == (old(self).reads.sure || some_sure(reads(*left)))
                &&& says_listed(*old(self), how, *left, values@, r)
            },
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn looked_up(
        &mut self,
        left: &Expr,
        how: How,
        values: &[Expr],
        literals: Option<Vec<Literal>>,
        texts: Option<Vec<String>>,
    ) -> Looked {
        let script = !is_field(left);
        let folded = matches!(how, How::InFold | How::Is | How::LikeFold | How::RegexFold);
        let kind = self.kind(left);
        self.reads.signs = matches!(how, How::In) && any_zero(values, script, kind);
        proof_decl! { let ghost start = *self; }
        let Number {
            val: of,
            sign: zeros,
        } = self.number(left);
        proof_decl! { let ghost (number, term) = (*self, of.term); }
        proof! {
            if left.says is Field && old(self).reads.script is None {
                assert(!may_be(*left));
                assert forall|q: Asked, w: World, at: Scope|
                    #![trigger old(self).fits(q, w, at)]
                    old(self).fits(q, w, at) implies worth(w, term, at, value_of(q, field_name(*left))) by {
                    assert(start.fits(q, w, at));
                }
            }
        }
        // What reads no field is compared as it is, but with a plain text.
        let constant = !reads_a_field(left);
        let case = if folded { self.folds() } else { Case::Exact };
        proof! {
            if left.says is Field && old(self).reads.script is None {
                lemma_read(values@, literals, texts);
            }
        }
        match (how, literals, texts) {
            (How::In, Some(all), _) => {
                proof_decl! { let ghost signed = zeros is Some; }
                let r = self.looked_in(left, of.term, zeros, kind, values, all.as_slice(), script);
                proof! {
                    if left.says is Field && old(self).reads.script is None {
                        assert forall|q: Asked, w: World, at: Scope|
                            #![trigger old(self).fits(q, w, at)]
                            old(self).fits(q, w, at) implies number_kind(q, *left) == kind.means() by {
                            assert(start.fits(q, w, at));
                        }
                        assert forall|q: Asked, w: World, at: Scope|
                            #![trigger old(self).fits(q, w, at)]
                            old(self).fits(q, w, at) implies !signed by {
                            assert(start.fits(q, w, at));
                        }
                        lemma_in_all(*old(self), term, *left, values@, kind, all@, signed, r);
                    }
                }
                r
            }
            (How::InFold, _, Some(texts)) => {
                let r = Looked::Holds(among_texts(of.term, Some(case), texts.as_slice()));
                proof! {
                    if left.says is Field && old(self).reads.script is None {
                        lemma_fold_all(*old(self), term, *left, values@, texts@, r);
                    }
                }
                r
            }
            (How::Is | How::Like | How::LikeFold, _, Some(texts)) => {
                // `like` finds no empty text in the index.
                let empty = script || matches!(how, How::Is);
                let kept = kept_texts(texts.as_slice(), empty);
                proof! {
                    if left.says is Field {
                        assert(names_a_field(*left));
                    }
                }
                let r = Looked::Holds(self.patterns(&of.term, folded, constant, kept.as_slice()));
                proof! {
                    if left.says is Field && old(self).reads.script is None {
                        lemma_pattern_all(*old(self), term, how, *left, values@, texts@, kept@, r);
                    }
                }
                r
            }
            (How::Regex | How::RegexFold, _, Some(texts)) => {
                let case = if folded && !constant {
                    Case::Ascii
                } else {
                    Case::Exact
                };
                // An empty pattern among others is read in its own way.
                let made = if texts.len() == 1 || all_filled(texts.as_slice()) {
                    self.expressions(&of.term, case, texts.as_slice())
                } else {
                    None
                };
                proof_decl! { let ghost held = made; }
                let r = match made {
                    Some(made) => Looked::Holds(made),
                    None => Looked::Boxed { constant: false },
                };
                proof! {
                    if left.says is Field && old(self).reads.script is None {
                        assert(names_a_field(*left));
                        assert((case is Ascii) == (how is RegexFold));
                        lemma_regex_all(*old(self), term, how, *left, values@, texts@, held, r);
                    }
                }
                r
            }
            (_, _literals, _texts) => {
                proof! {
                    if left.says is Field && old(self).reads.script is None {
                        lemma_boxed_all(*old(self), how, *left, values@, _literals, _texts);
                    }
                }
                Looked::Boxed { constant: false }
            }
        }
    }

    /// `in` of one literal or more.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < all@.len() ==> is_sound(#[trigger] all@[i]),
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            final(self).reads == old(self).reads,
            !script ==> (r matches Looked::Boxed { constant } ==> !constant),
            !script && zeros is None ==> match r {
                Looked::Boxed { constant } => !constant && kind is Unknown && exists|i: int|
                    0 <= i < all@.len() && written_minus(#[trigger] meant(all@)[i]),
                Looked::Holds(p) => !(kind is Unknown && exists|i: int|
                    0 <= i < all@.len() && written_minus(#[trigger] meant(all@)[i])) && forall|
                    q: Asked,
                    w: World,
                    at: Scope,
                    v: Value,
                |
                    #![trigger worth(w, of, at, v), found_in(q, kind, v, meant(all@))]
                    q.env == w.env && q.own == w.module.tokenizers && worth(w, of, at, v)
                        ==> true_when(w, p, at, found_in(q, kind, v, meant(all@))),
            },
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "what `looked_up` computed of the list"
    )]
    fn looked_in(
        &mut self,
        left: &Expr,
        of: Term,
        zeros: Option<Term>,
        kind: Kind,
        values: &[Expr],
        all: &[Literal],
        script: bool,
    ) -> Looked {
        // In an `or` it makes `==` of one value.
        if script && self.merged.ored && one_literal(all) && self.another_among(left, values) {
            return Looked::Boxed { constant: true };
        }
        let signed = zeros.is_some();
        let Some(read) = left_beside(all, script, signed, kind) else {
            return Looked::Boxed { constant: false };
        };
        proof_decl! { let ghost left_of = read@; }
        let holds = if read.is_empty() {
            let r = self.never(left);
            proof! {
                assert forall|w: World, at: Scope, v: Value| #![trigger worth(w, of, at, v)]
                    worth(w, of, at, v) implies true_when(
                        w,
                        r,
                        at,
                        meets(w, v, meant_values(left_of)),
                    ) by {
                    lemma_meets_nothing(w, v, meant_values(left_of));
                }
            }
            r
        } else {
            one_of_literals(of, zeros, read.as_slice())
        };
        proof! {
            if !script && zeros is None {
                assert forall|q: Asked, w: World, at: Scope, v: Value|
                    #![trigger worth(w, of, at, v), found_in(q, kind, v, meant(all@))]
                    q.env == w.env && q.own == w.module.tokenizers && worth(w, of, at, v)
                        implies true_when(w, holds, at, found_in(q, kind, v, meant(all@))) by {
                    lemma_in_read(q, w, v, kind, meant(all@), left_of);
                }
            }
        }
        Looked::Holds(holds)
    }

    /// Whether another `==` may make a list of one of these.
    fn another_among(&self, left: &Expr, values: &[Expr]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= values@.len(),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            if self.is_another_in_a_list(left, &values[i]) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// A lookup that a box says.
    #[verus_spec(r =>
        ensures
            followed(*old(self), *final(self)),
            old(self).reads.script is None ==> final(self).reads.script is None,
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
                old(self).reads.script is None ==> self.reads.script is None,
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
    #[verus_spec(r =>
        requires
            texts@.len() == 1 || forall|i: int|
                0 <= i < texts@.len() ==> (#[trigger] texts@[i])@.len() > 0,
        ensures
            self.reads.script is None ==> match r {
                None => unsaid_regex(case is Ascii, true, text_views(texts@)),
                Some(p) => !unsaid_regex(case is Ascii, true, text_views(texts@)) && forall|
                    q: Asked,
                    w: World,
                    at: Scope,
                    v: Value,
                |
                    #![trigger worth(w, *of, at, v), index_regex(q, case is Ascii, v, text_views(texts@))]
                    q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v)
                        && !every_expression(text_views(texts@))
                        ==> true_when(
                        w,
                        p,
                        at,
                        index_regex(q, case is Ascii, v, text_views(texts@)),
                    ),
            },
    )]
    fn expressions(&self, of: &Term, case: Case, texts: &[String]) -> Option<Predicate> {
        proof! {
            let views = text_views(texts@);
            assert(forall|i: int| 0 <= i < views.len() ==> #[trigger] views[i] == texts@[i]@);
        }
        // Elasticsearch reads a list as one expression, and asks for the text where
        // one alone matches that.
        if texts.len() > 1 && one_text(&union(texts)).is_some() {
            return None;
        }
        if self.reads.script.is_none() {
            proof! {
                let views = text_views(texts@);
                if texts@.len() != 1 {
                    assert forall|i: int| 0 <= i < views.len() implies (#[trigger] views[i]).len() > 0 by {
                        assert(texts@[i]@.len() > 0);
                    }
                    if texts@.len() == 0 {
                        assert(views =~= Seq::<Seq<char>>::empty());
                    }
                }
                assert(!every_expression(views) ==> asks_each(views));
            }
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
                worth(w, *of, at, v) && (self.reads.script is None || texts@.filter(
                    wild_one(),
                ).len() == 0) ==> true_when(
                    w,
                    r,
                    at,
                    among_of(w,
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
                worth(w, *of, at, v) && (!script || wild@.len() == 0) implies true_when(
                    w,
                    r,
                    at,
                    among_of(w, case, v, plain@) || wild@.len() > 0 && matched(w, script, folded && !constant, v, wild@),
                ) by {
                let a = among_of(w, case, v, plain@);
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
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (a || b)) by {
                    if a {
                        assert(hold[0]);
                    }
                    if b {
                        assert(hold[hold.len() - 1]);
                    }
                }
                lemma_one_of_holds(w, r, all, at, hold, a, b);
            }
        }
        r
    }

    /// Whether a value matches one of some patterns with a wildcard. Of the index it
    /// is a glob, which reads a `\` as itself and `*` and `?` as wildcards; what a
    /// script is given is not claimed here.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, v: Value|
                #![trigger worth(w, *of, at, v)]
                worth(w, *of, at, v) && self.reads.script is None ==> true_when(
                    w,
                    r,
                    at,
                    matched(w, false, folded && !constant, v, wild@),
                ),
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn wildcards(&self, of: &Term, folded: bool, constant: bool, wild: &[String]) -> Predicate {
        let case = if folded && !constant {
            Case::Ascii
        } else {
            Case::Exact
        };
        // A script makes a regular expression of the pattern.
        let script = self.reads.script.is_some();
        let op = if script {
            Op::Regex(Choice::of(case), Dialect::Re2, "", Span::Whole)
        } else {
            Op::Glob(Choice::of(case), Wildcards::StarMark)
        };
        let mut made: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= wild@.len(),
                made@.len() == i,
                !script ==> forall|j: int, w: World, at: Scope|
                    #![trigger worth(w, made@[j], at, Value::Str(doubled(wild@[j]@)))]
                    0 <= j < i ==> worth(w, made@[j], at, Value::Str(doubled(wild@[j]@))),
            decreases wild@.len() - i,
        ))]
        while i < wild.len() {
            let text = if script {
                expression(wild[i].as_str())
            } else {
                glob(wild[i].as_str())
            };
            let term = Term::text(text.as_str());
            proof! {
                if !script {
                    assert(text@ == doubled(wild@[i as int]@));
                    assert forall|w: World, at: Scope|
                        #![trigger worth(w, term, at, Value::Str(doubled(wild@[i as int]@)))]
                        worth(w, term, at, Value::Str(doubled(wild@[i as int]@))) by {
                        lemma_text_worth(w, term, at, text@);
                    }
                }
            }
            made.push(term);
            i += 1;
        }
        proof_decl! { let ghost given = made@; }
        let own = of.again();
        let r = test(own, op, made);
        proof! {
            if !script {
                reveal(matched);
                let patterns = wild@.map_values(|t: String| t@);
                let values = patterns.map_values(|p: Seq<char>| Value::Str(doubled(p)));
                assert forall|w: World, at: Scope, v: Value|
                    #![trigger worth(w, *of, at, v)]
                    worth(w, *of, at, v) implies true_when(
                        w,
                        r,
                        at,
                        matched(w, false, folded && !constant, v, wild@),
                    ) by {
                    assert(worth(w, own, at, v));
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                        w,
                        p,
                        at,
                        matched(w, false, folded && !constant, v, wild@),
                    ) by {
                        case.lemma_reads();
                        Wildcards::StarMark.lemma_reads();
                        assert forall|j: int| 0 <= j < given.len() implies worth(
                            w,
                            #[trigger] given[j],
                            at,
                            values[j],
                        ) && !(values[j] is List) by {
                            assert(values[j] == Value::Str(doubled(wild@[j]@)));
                        }
                        lemma_tests_tell(w, p, own, op, given, at, v, values);
                        lemma_globs(w.env, w.module.tokenizers, v, patterns, case);
                        assert forall|k: int| 0 <= k < patterns.len() implies #[trigger] patterns[k]
                            == wild@[k]@ by {}
                        assert((exists|k: int|
                            0 <= k < patterns.len() && glob::is_like(
                                v,
                                like_shape(#[trigger] patterns[k]),
                                case,
                            )) == matched(w, false, folded && !constant, v, wild@)) by {
                            if exists|k: int|
                                0 <= k < patterns.len() && glob::is_like(
                                    v,
                                    like_shape(#[trigger] patterns[k]),
                                    case,
                                ) {
                                let k = choose|k: int|
                                    0 <= k < patterns.len() && glob::is_like(
                                        v,
                                        like_shape(#[trigger] patterns[k]),
                                        case,
                                    );
                                assert(glob::is_like(v, like_shape(wild@[k]@), case));
                            }
                            if matched(w, false, folded && !constant, v, wild@) {
                                let k = choose|k: int|
                                    0 <= k < wild@.len() && glob::is_like(
                                        v,
                                        like_shape(#[trigger] wild@[k]@),
                                        case,
                                    );
                                assert(glob::is_like(v, like_shape(patterns[k]), case));
                            }
                        }
                    }
                }
            }
        }
        r
    }
}

verus! {

/// A pattern as `like` reads it, written for the index: a `\` before each `\`.
proof fn lemma_doubled_is_pattern(text: Seq<char>)
    ensures
        glob::pattern_of(like_shape(text)) == doubled(text),
    decreases text.len(),
{
    if text.len() > 0 {
        lemma_doubled_is_pattern(text.skip(1));
        assert(like_shape(text).skip(1) =~= like_shape(text.skip(1)));
        let c = text[0];
        let part = like_shape(text)[0];
        assert(like_shape(text).len() == text.len());
        if c == '*' || c == '?' {
            assert(part == if c == '*' {
                glob::Part::Run
            } else {
                glob::Part::One
            });
            assert(doubled(text) =~= seq![c] + doubled(text.skip(1)));
        } else {
            assert(part == glob::Part::Is(seq![c]));
            assert(seq![c].skip(1) =~= Seq::<char>::empty());
            reveal_with_fuel(glob::escaped, 2);
            if c == '\\' {
                assert(glob::escaped(seq![c]) =~= seq!['\\', '\\']);
            } else {
                assert(glob::escaped(seq![c]) =~= seq![c]);
            }
            assert(doubled(text) =~= glob::escaped(seq![c]) + doubled(text.skip(1)));
        }
        assert(glob::pattern_of(like_shape(text)) =~= (match part {
            glob::Part::Is(t) => glob::escaped(t),
            glob::Part::Run => seq!['*'],
            glob::Part::One => seq!['?'],
        }) + glob::pattern_of(like_shape(text).skip(1)));
    }
}

/// The definition's test of the patterns of `like` is that one of a value's texts
/// is like one of them.
proof fn lemma_globs(
    e: Env,
    own: Map<Seq<char>, Seq<char>>,
    v: Value,
    patterns: Seq<Seq<char>>,
    case: Case,
)
    ensures
        one_meets(
            e,
            own,
            means::Op::Glob(means::Choice::Set(Wildcards::StarMark)),
            case,
            v,
            patterns.map_values(|p: Seq<char>| Value::Str(doubled(p))),
        ) == exists|k: int|
            0 <= k < patterns.len() && glob::is_like(v, like_shape(#[trigger] patterns[k]), case),
{
    reveal(on_texts);
    let op = means::Op::Glob(means::Choice::Set(Wildcards::StarMark));
    let all = listed(one(v));
    let values = patterns.map_values(|p: Seq<char>| Value::Str(doubled(p)));
    assert forall|i: int, k: int| 0 <= i < all.len() && 0 <= k < patterns.len() implies (compare(
        e,
        own,
        plain(op, case),
        #[trigger] all[i],
        #[trigger] values[k],
    ) is True) == (one(all[i]) matches Value::Str(s) && globbed(
        fold(case, s),
        glob::shape(like_shape(patterns[k]), case),
    )) by {
        lemma_doubled_is_pattern(patterns[k]);
        glob::lemma_pattern(like_shape(patterns[k]), case);
    }
    if one_meets(e, own, op, case, v, values) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < all.len() && 0 <= j < values.len() && #[trigger] compare(
                e,
                own,
                plain(op, case),
                all[i],
                values[j],
            ) is True;
        assert(glob::is_like(v, like_shape(patterns[j]), case));
    }
    if exists|k: int|
        0 <= k < patterns.len() && glob::is_like(v, like_shape(#[trigger] patterns[k]), case) {
        let k = choose|k: int|
            0 <= k < patterns.len() && glob::is_like(v, like_shape(#[trigger] patterns[k]), case);
        let i = choose|i: int|
            0 <= i < all.len() && (one(#[trigger] all[i]) matches Value::Str(s) && globbed(
                fold(case, s),
                glob::shape(like_shape(patterns[k]), case),
            ));
        assert(compare(e, own, plain(op, case), all[i], values[k]) is True);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lucenes_library_tells_what_a_pattern_matches() {
        assert_eq!(one_text("a").as_deref(), Some("a"));
        assert_eq!(one_text("a*"), None);
        assert!(every_text(".*"));
        assert!(!every_text("a.*"));
        // What the library does not read is not said to match.
        assert!(!every_text("("));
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
