//! What an expression of a condition looks like: the literals, fields and
//! `null`s it has, without lowering it.

use super::Left;
use super::listed::one_text;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::exact;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{anywhere, mapped_in, unplussed};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{all_stars, one_text_in, patterns_in};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    calc_of, literal_in, names_a_field, number_written, run_names, some_names,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, is_mapped};
#[cfg(verus_keep_ghost)]
use crate::eql::value::lemma_finite;
use crate::eql::value::{Literal, MINUS, java_double, wild};
#[cfg(verus_keep_ghost)]
use crate::indexed::Written;
use crate::texts::number::{double, finite};
use opentide_eql::reading::{Calc, Expr, How, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
use opentide_mir::spelled::{characters, digits};
use opentide_mir::{Value as Read, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{leading, unsigned};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

/// An expression without a `+` before it, which Elasticsearch drops.
#[verus_spec(r =>
    ensures
        *r == unplussed(*node),
    decreases node,
)]
pub(super) fn without_plus(node: &Expr) -> &Expr {
    match &node.says {
        Says::Signed { minus: false, of } => without_plus(of),
        _ => node,
    }
}

/// Whether a function is one of arithmetic.
#[verus_spec(r =>
    ensures
        r == meaning::conditions::is_arithmetic(name@),
        r == calc_of(name@) is Some,
)]
pub(super) fn is_arithmetic(name: &str) -> bool {
    calculation(name).is_some()
}

/// The operator of a function of arithmetic.
#[verus_spec(r => ensures r == calc_of(name@))]
pub(super) fn calculation(name: &str) -> Option<Calc> {
    if name == "add" {
        Some(Calc::Add)
    } else if name == "subtract" {
        Some(Calc::Subtract)
    } else if name == "multiply" {
        Some(Calc::Multiply)
    } else if name == "divide" {
        Some(Calc::Divide)
    } else if name == "modulo" {
        Some(Calc::Modulo)
    } else {
        None
    }
}

/// Whether a literal is the number -0.0, which Java tells from 0.
#[verus_spec(r =>
    ensures
        r == (literal.means() matches Written::Real(bits, _) && bits == 0x8000_0000_0000_0000u64),
)]
pub(super) fn is_minus_zero(literal: &Literal) -> bool {
    match literal {
        Literal::Real(x, _) => x.to_bits() == MINUS,
        _ => false,
    }
}

/// The literal an expression is, a sign before a number being part of it.
#[verus_spec(r =>
    ensures
        match r {
            Some(of) => literal_in(*node) == Some(of.means()) && of != Literal::Int(i64::MIN)
                && (of matches Literal::Real(x, _) ==> x.is_finite_spec()),
            None => literal_in(*node) is None,
        },
    decreases node,
)]
pub(in crate::eql) fn literal_of(node: &Expr) -> Option<Literal> {
    match &node.says {
        Says::Null => Some(Literal::Null),
        Says::Bool(is) => Some(Literal::Bool(*is)),
        Says::Text(text) => Some(Literal::Text(text.clone())),
        Says::Number(raw) => written(raw),
        Says::Signed { minus, of } => {
            let of = literal_of(of)?;
            match of {
                Literal::Int(_) | Literal::Real(..) => {
                    if *minus {
                        of.negative()
                    } else {
                        Some(of)
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The literals some expressions are, where each is one.
#[verus_spec(r =>
    ensures
        match r {
            Some(all) => all@.len() == nodes@.len() && forall|i: int|
                0 <= i < all@.len() ==> literal_in(nodes@[i]) == Some((#[trigger] all@[i]).means()),
            None => exists|i: int|
                0 <= i < nodes@.len() && literal_in(#[trigger] nodes@[i]) is None,
        },
)]
pub(super) fn literals_of(nodes: &[Expr]) -> Option<Vec<Literal>> {
    let mut all: Vec<Literal> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= nodes@.len(),
            all@.len() == i,
            forall|j: int|
                0 <= j < i ==> literal_in(nodes@[j]) == Some((#[trigger] all@[j]).means()),
        decreases nodes@.len() - i,
    ))]
    while i < nodes.len() {
        all.push(literal_of(&nodes[i])?);
        i += 1;
    }
    Some(all)
}

/// The texts of some literals, where each is a text.
#[verus_spec(r =>
    ensures
        match r {
            Some(texts) => texts@.len() == literals@.len() && forall|i: int|
                0 <= i < texts@.len() ==> (#[trigger] literals@[i]).means() == Written::Text(
                    texts@[i]@,
                ),
            None => exists|i: int|
                0 <= i < literals@.len() && !((#[trigger] literals@[i]).means() is Text),
        },
)]
pub(super) fn all_texts(literals: Vec<Literal>) -> Option<Vec<String>> {
    let mut texts: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= literals@.len(),
            texts@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] literals@[j]).means() == Written::Text(texts@[j]@),
        decreases literals@.len() - i,
    ))]
    while i < literals.len() {
        let Literal::Text(text) = &literals[i] else {
            return None;
        };
        texts.push(text.clone());
        i += 1;
    }
    Some(texts)
}

/// The texts of the literals that are not `null`, where each is a text.
#[verus_spec(r =>
    ensures
        match r {
            Some(texts) => text_views(texts@) == patterns_in(meant(literals@)) && forall|i: int|
                0 <= i < literals@.len() ==> (#[trigger] literals@[i]).means() is Text
                    || literals@[i].means() is Null,
            None => exists|i: int|
                0 <= i < literals@.len() && !((#[trigger] literals@[i]).means() is Text)
                    && !(literals@[i].means() is Null),
        },
)]
pub(super) fn texts_but_null(literals: &[Literal]) -> Option<Vec<String>> {
    let mut texts: Vec<String> = Vec::new();
    let mut i = 0;
    proof! { lemma_patterns_none(meant(literals@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= literals@.len(),
            text_views(texts@) == patterns_in(meant(literals@).take(i as int)),
            forall|j: int| 0 <= j < i ==> (#[trigger] literals@[j]).means() is Text || literals@[j].means() is Null,
        decreases literals@.len() - i,
    ))]
    while i < literals.len() {
        proof_decl! { let ghost before = texts@; }
        proof! { lemma_patterns_step(meant(literals@), i as int); }
        match &literals[i] {
            Literal::Text(text) => {
                texts.push(text.clone());
                proof! { assert(text_views(texts@) =~= text_views(before).push(text@)); }
            }
            Literal::Null => {}
            _ => return None,
        }
        i += 1;
    }
    proof! { assert(meant(literals@).take(literals@.len() as int) =~= meant(literals@)); }
    Some(texts)
}

/// Whether an operator with a pattern is `==`: `like "a"`, and a `regex` that
/// one text alone matches.
#[verus_spec(r => ensures r == one_text_alone(how, values@))]
pub(super) fn is_one_text(how: How, values: &[Expr]) -> bool {
    proof_decl! { let ghost given = values@; }
    let Some(literals) = literals_of(values) else {
        proof! { lemma_not_alone(how, given); }
        return false;
    };
    proof_decl! { let ghost meant = literals@; }
    let Some(texts) = all_texts(literals) else {
        proof! {
            let i = choose|i: int| 0 <= i < meant.len() && !((#[trigger] meant[i]).means() is Text);
            assert(literal_in(given[i]) == Some(meant[i].means()));
            lemma_not_alone(how, given);
        }
        return false;
    };
    proof! {
        assert forall|i: int| 0 <= i < given.len() implies literal_in(#[trigger] given[i]) == Some(Written::Text(texts@[i]@)) by {
            assert(meant[i].means() == Written::Text(texts@[i]@));
        }
    }
    if matches!(how, How::Like) {
        if texts.is_empty() {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= texts@.len(),
                texts@.len() == given.len(),
                given == values@,
                how == How::Like,
                forall|j: int| 0 <= j < given.len() ==> literal_in(#[trigger] given[j]) == Some(Written::Text(texts@[j]@)),
                forall|j: int| 0 <= j < i ==> exact((#[trigger] texts@[j])@),
            decreases texts@.len() - i,
        ))]
        while i < texts.len() {
            if wild(&texts[i]) || texts[i].as_str().unicode_len() == 0 {
                proof! { assert(literal_in(given[i as int]) == Some(Written::Text(texts@[i as int]@))); }
                return false;
            }
            i += 1;
        }
        proof! {
            assert forall|j: int| 0 <= j < given.len() implies (literal_in(#[trigger] given[j]) matches Some(Written::Text(p)) && exact(p)) by {
                assert(exact(texts@[j]@));
            }
        }
        true
    } else if matches!(how, How::Regex) && texts.len() == 1 {
        proof! { assert(literal_in(given[0]) == Some(Written::Text(texts@[0]@))); }
        one_text(&texts[0]).is_some()
    } else {
        false
    }
}

verus! {

/// What the literals are.
pub(super) open spec fn meant(of: Seq<Literal>) -> Seq<Written> {
    of.map_values(|l: Literal| l.means())
}

/// The characters of each text.
pub(super) open spec fn text_views(of: Seq<String>) -> Seq<Seq<char>> {
    of.map_values(|t: String| t@)
}

/// Whether an operator with a pattern asks what `==` does.
pub(super) open spec fn one_text_alone(how: How, values: Seq<Expr>) -> bool {
    match how {
        How::Like => values.len() > 0 && forall|i: int|
            0 <= i < values.len() ==> (literal_in(#[trigger] values[i]) matches Some(
                Written::Text(p),
            ) && exact(p)),
        How::Regex => values.len() == 1 && (literal_in(values[0]) matches Some(Written::Text(p))
            && one_text_in(p) is Some),
        _ => false,
    }
}

proof fn lemma_not_alone(how: How, values: Seq<Expr>)
    requires
        exists|i: int|
            0 <= i < values.len() && !(literal_in(#[trigger] values[i]) matches Some(w)
                && w is Text),
    ensures
        !one_text_alone(how, values),
{
    let i = choose|i: int|
        0 <= i < values.len() && !(literal_in(#[trigger] values[i]) matches Some(w) && w is Text);
    if how is Like && one_text_alone(how, values) {
        assert(literal_in(values[i]) matches Some(Written::Text(p)) && exact(p));
    }
}

proof fn lemma_patterns_none(among: Seq<Written>)
    ensures
        patterns_in(among.take(0)) == Seq::<Seq<char>>::empty(),
{
    reveal(Seq::filter);
    assert(among.take(0) =~= Seq::<Written>::empty());
    assert(patterns_in(among.take(0)) =~= Seq::<Seq<char>>::empty());
}

proof fn lemma_patterns_step(among: Seq<Written>, n: int)
    requires
        0 <= n < among.len(),
    ensures
        patterns_in(among.take(n + 1)) == if among[n] is Text {
            patterns_in(among.take(n)).push(among[n]->Text_0)
        } else {
            patterns_in(among.take(n))
        },
{
    reveal(Seq::filter);
    let text = |of: Written| of is Text;
    assert(among.take(n + 1).drop_last() =~= among.take(n));
    assert(among.take(n + 1).last() == among[n]);
    if among[n] is Text {
        assert(among.take(n + 1).filter(text) =~= among.take(n).filter(text).push(among[n]));
    } else {
        assert(among.take(n + 1).filter(text) =~= among.take(n).filter(text));
    }
    assert(patterns_in(among.take(n + 1)) =~= if among[n] is Text {
        patterns_in(among.take(n)).push(among[n]->Text_0)
    } else {
        patterns_in(among.take(n))
    });
}

} // verus!

/// Whether an expression is a condition and not a value.
#[verus_spec(r => ensures r == meaning::conditions::is_condition(*node))]
pub(super) fn is_condition(node: &Expr) -> bool {
    match &node.says {
        Says::And(_) | Says::Or(_) | Says::Not(_) | Says::Compare(..) | Says::Among { .. } => true,
        Says::Call { name, .. } => {
            let name = name.as_str();
            name == "startsWith"
                || name == "endsWith"
                || name == "stringContains"
                || name == "cidrMatch"
        }
        _ => false,
    }
}

/// What of a sum is null before any event is read.
#[verus_verify]
pub(super) enum Nulls {
    None,
    /// The literal.
    Literal,
    /// An optional field beside another one, where no index has it.
    Field(String),
}

/// The `null` in a computation of numbers, or the optional field of one.
#[verus_spec(r =>
    ensures
        r is Literal <==> meaning::conditions::run_with_null(*node),
        r is Field <==> meaning::conditions::optional_among(*node),
        r matches Nulls::Field(name) ==> anywhere(*node, meaning::conditions::runs())
            && !meaning::conditions::has_null(*node) && anywhere(*node, written_as(name@, true))
            && exists|other: Seq<char>| other != name@ && #[trigger] anywhere(*node, named(other)),
)]
pub(super) fn nulls_in(node: &Expr) -> Nulls {
    if !has_run(node) {
        return Nulls::None;
    }
    if has_null(node) {
        return Nulls::Literal;
    }
    let fields = fields_in(node);
    let two = fields.len() >= 2;
    proof! { lemma_two_names(*node, fields@); }
    if !two {
        return Nulls::None;
    }
    match optional_name(node) {
        Some(name) => {
            proof! { lemma_another(*node, name@); }
            Nulls::Field(name)
        }
        None => Nulls::None,
    }
}

/// The name of an optional field it reads, where it reads one.
#[verus_spec(r =>
    ensures
        match r {
            Some(name) => anywhere(*node, written_as(name@, true)) && anywhere(*node, meaning::conditions::optionals()),
            None => !anywhere(*node, meaning::conditions::optionals()),
        },
    decreases node,
)]
fn optional_name(node: &Expr) -> Option<String> {
    if let Says::Field {
        name,
        optional: true,
    } = &node.says
    {
        return Some(name.clone());
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            !meaning::conditions::optionals()(*node),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !anywhere(#[trigger] parts_of(*node)[i], meaning::conditions::optionals()),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if let Some(name) = optional_name(parts[n]) {
            proof! {
                assert(anywhere(parts_of(*node)[n as int], written_as(name@, true)));
                assert(anywhere(parts_of(*node)[n as int], meaning::conditions::optionals()));
            }
            return Some(name);
        }
        n += 1;
    }
    None
}

/// Whether a pattern is nothing but `*`.
#[verus_spec(r => ensures r == all_stars(pattern@))]
pub(super) fn any_text(pattern: &str) -> bool {
    let all = characters(pattern);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == pattern@,
            forall|j: int| 0 <= j < i ==> #[trigger] all@[j] == '*',
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] != '*' {
            proof! { assert(pattern@[i as int] != '*'); }
            return false;
        }
        i += 1;
    }
    !all.is_empty()
}

/// The literal of a number as written: digits alone are a whole number.
#[verus_spec(r =>
    ensures
        match r {
            Some(of) => number_written(raw@) == Some(of.means()) && (of matches Literal::Int(n)
                ==> n >= 0) && (of matches Literal::Real(x, _) ==> x.is_finite_spec()) && (of is Int
                || of is Real),
            None => number_written(raw@) is None,
        },
)]
pub(super) fn written(raw: &str) -> Option<Literal> {
    let all = characters(raw);
    let alone = digits(all.as_slice(), 0) == all.len();
    proof! { assert(raw@.skip(0) =~= raw@); }
    proof! {
        if leading(raw@) == raw@.len() {
            lemma_digits_alone(raw@);
        }
    }
    match read_number(raw)? {
        Read::Int(n) if alone => Some(Literal::Int(n)),
        Read::Real(bits) if !alone && finite(bits) => {
            let x = double(bits);
            proof! { lemma_finite(x); }
            Some(Literal::Real(x, java_double(x)))
        }
        _ => None,
    }
}

/// Whether an expression is a field, also one without a name.
#[verus_spec(r => ensures r == meaning::values::is_field(*node))]
pub(super) fn is_field(node: &Expr) -> bool {
    matches!(node.says, Says::Field { .. } | Says::Unnamed(_))
}

/// Whether an expression reads a field.
#[verus_spec(r =>
    ensures
        r == names_a_field(*node),
    decreases node,
)]
pub(super) fn reads_a_field(node: &Expr) -> bool {
    proof! { lemma_names(*node); }
    if is_field(node) {
        return true;
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !names_a_field(#[trigger] parts_of(*node)[i]),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if reads_a_field(parts[n]) {
            proof! {
                lemma_names(*node);
                assert(names_a_field(parts_of(*node)[n as int]));
            }
            return true;
        }
        n += 1;
    }
    proof! { lemma_names(*node); }
    false
}

/// Whether it reads one that is not optional, or one without a name.
#[verus_spec(r =>
    ensures
        r == anywhere(*node, is_sure()),
    decreases node,
)]
pub(super) fn reads_a_sure_field(node: &Expr) -> bool {
    if matches!(
        node.says,
        Says::Field {
            optional: false,
            ..
        } | Says::Unnamed(_)
    ) {
        return true;
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !anywhere(#[trigger] parts_of(*node)[i], is_sure()),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if reads_a_sure_field(parts[n]) {
            proof! { assert(anywhere(parts_of(*node)[n as int], is_sure())); }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether it is `null` before any event is read: the word, or arithmetic on it.
#[verus_spec(r =>
    ensures
        r == null_before(*node),
    decreases node,
)]
pub(super) fn is_null(node: &Expr) -> bool {
    match &node.says {
        Says::Null => return true,
        Says::Signed { .. } | Says::Math(..) => {}
        Says::Call { name, .. } if is_arithmetic(name) => {}
        _ => return false,
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !null_before(#[trigger] parts_of(*node)[i]),
            node.says is Signed || node.says is Math || (node.says matches Says::Call { name, .. }
                && meaning::conditions::is_arithmetic(name@)),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if is_null(parts[n]) {
            proof! { assert(null_before(parts_of(*node)[n as int])); }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether it is nothing but remainders, which the planner does not solve.
#[verus_spec(r => ensures r == meaning::conditions::is_remainder(*node))]
pub(super) fn is_remainder(node: &Expr) -> bool {
    match &node.says {
        Says::Math(_, rest) => {
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= rest@.len(),
                    node.says matches Says::Math(_, of) && of@ == rest@,
                    forall|i: int| 0 <= i < n ==> (#[trigger] rest@[i]).0 is Modulo,
                decreases rest@.len() - n,
            ))]
            while n < rest.len() {
                if !matches!(rest[n].0, Calc::Modulo) {
                    proof! { assert(!(rest@[n as int].0 is Modulo)); }
                    return false;
                }
                n += 1;
            }
            true
        }
        Says::Call { name, .. } => name.as_str() == "modulo",
        _ => false,
    }
}

/// Whether a side of a comparison reads no field.
#[verus_spec(r =>
    ensures
        r == match left {
            Left::One(node) => !names_a_field(*node),
            Left::Run(first, rest) => !names_a_field(*first) && !run_names(rest@),
        },
)]
pub(super) fn constant(left: Left<'_>) -> bool {
    match left {
        Left::One(node) => !reads_a_field(node),
        Left::Run(first, rest) => {
            if reads_a_field(first) {
                return false;
            }
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= rest@.len(),
                    !names_a_field(*first),
                    left == Left::Run(first, rest),
                    forall|i: int| 0 <= i < n ==> !names_a_field(#[trigger] rest@[i].1),
                decreases rest@.len() - n,
            ))]
            while n < rest.len() {
                if reads_a_field(&rest[n].1) {
                    proof! {
                        lemma_run_names(rest@);
                        assert(names_a_field(rest@[n as int].1));
                    }
                    return false;
                }
                n += 1;
            }
            proof! { lemma_run_names(rest@); }
            true
        }
    }
}

/// Whether it computes with numbers: in a run, or by a function of arithmetic.
#[verus_spec(r =>
    ensures
        r == anywhere(*node, meaning::conditions::runs()),
    decreases node,
)]
pub(super) fn has_run(node: &Expr) -> bool {
    match &node.says {
        Says::Math(..) => return true,
        Says::Call { name, .. } if is_arithmetic(name) => return true,
        _ => {}
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            !meaning::conditions::is_run(*node),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !anywhere(#[trigger] parts_of(*node)[i], meaning::conditions::runs()),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if has_run(parts[n]) {
            proof! { assert(anywhere(parts_of(*node)[n as int], meaning::conditions::runs())); }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether it writes `null`.
#[verus_spec(r =>
    ensures
        r == meaning::conditions::has_null(*node),
    decreases node,
)]
pub(super) fn has_null(node: &Expr) -> bool {
    if matches!(node.says, Says::Null) {
        return true;
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            !(node.says is Null),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !meaning::conditions::has_null(#[trigger] parts_of(*node)[i]),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if has_null(parts[n]) {
            proof! { assert(meaning::conditions::has_null(parts_of(*node)[n as int])); }
            return true;
        }
        n += 1;
    }
    false
}

/// The fields an expression reads, once each, and whether each is optional.
#[verus_spec(r =>
    ensures
        read_from(*node, r@),
        forall|name: Seq<char>| #[trigger] anywhere(*node, named(name)) ==> listed(r@, name),
)]
pub fn fields_in(node: &Expr) -> Vec<(String, bool)> {
    let mut all = Vec::new();
    gather_fields(node, &mut all);
    all
}

#[verus_spec(
    requires
        distinct(old(all)@),
    ensures
        distinct(final(all)@),
        final(all)@.len() >= old(all)@.len(),
        forall|i: int| 0 <= i < old(all)@.len() ==> final(all)@[i] == #[trigger] old(all)@[i],
        forall|i: int| old(all)@.len() <= i < final(all)@.len() ==> anywhere(*node, written_as((#[trigger] final(all)@[i]).0@, final(all)@[i].1)),
        forall|name: Seq<char>| #[trigger] anywhere(*node, named(name)) ==> listed(final(all)@, name),
    decreases node,
)]
fn gather_fields(node: &Expr, all: &mut Vec<(String, bool)>) {
    proof_decl! { let ghost was = all@; }
    match &node.says {
        Says::Field { name, optional } if !is_listed(all, name) => {
            all.push((name.clone(), *optional));
            proof! {
                assert(all@[was.len() as int].0@ == name@);
                assert(listed(all@, name@));
            }
        }
        _ => {}
    }
    proof_decl! { let ghost mine = all@; }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            distinct(all@),
            all@.len() >= mine.len() >= was.len(),
            forall|i: int| 0 <= i < mine.len() ==> all@[i] == #[trigger] mine[i],
            forall|i: int| 0 <= i < was.len() ==> mine[i] == #[trigger] was[i],
            forall|i: int| was.len() <= i < all@.len() ==> anywhere(*node, written_as((#[trigger] all@[i]).0@, all@[i].1)),
            node.says matches Says::Field { name, .. } ==> listed(all@, name@),
            forall|i: int, name: Seq<char>| 0 <= i < n && #[trigger] anywhere(parts_of(*node)[i], named(name)) ==> listed(all@, name),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof_decl! { let ghost before = all@; }
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        gather_fields(parts[n], all);
        proof! {
            lemma_kept(before, all@);
            assert forall|i: int| was.len() <= i < all@.len() implies anywhere(*node, written_as((#[trigger] all@[i]).0@, all@[i].1)) by {
                if i >= before.len() {
                    assert(anywhere(parts_of(*node)[n as int], written_as(all@[i].0@, all@[i].1)));
                } else {
                    assert(all@[i] == before[i]);
                }
            }
        }
        n += 1;
    }
    proof! {
        assert forall|name: Seq<char>| #[trigger] anywhere(*node, named(name)) implies listed(all@, name) by {
            if !named(name)(*node) {
                let i = choose|i: int| 0 <= i < parts_of(*node).len() && anywhere(#[trigger] parts_of(*node)[i], named(name));
            }
        }
    }
}

/// Whether a field of this name is listed.
#[verus_spec(r => ensures r == listed(all@, name@))]
fn is_listed(all: &[(String, bool)], name: &String) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ != name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i].0 == *name {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// A text of digits alone is read as the whole number it writes, where that is one of 64 bits.
proof fn lemma_digits_alone(s: Seq<char>)
    requires
        leading(s) == s.len(),
    ensures
        s.len() > 0 ==> {
            &&& opentide_semantics::text::is_number(s)
            &&& leading(unsigned(s)) == unsigned(s).len()
            &&& unsigned(s) == s
            &&& s[0] != '-'
        },
{
    if s.len() > 0 {
        assert('0' <= s[0] <= '9');
        assert(s.skip(s.len() as int) =~= Seq::<char>::empty());
    }
}

/// Whether it is a field that is not optional, or one without a name.
pub(super) open(super) spec fn is_sure() -> spec_fn(Expr) -> bool {
    |x: Expr|
        match x.says {
            Says::Field { optional, .. } => !optional,
            Says::Unnamed(_) => true,
            _ => false,
        }
}

/// Whether it is the field of this name.
pub open(super) spec fn named(name: Seq<char>) -> spec_fn(Expr) -> bool {
    |x: Expr| x.says matches Says::Field { name: of, .. } && of@ == name
}

/// The same, written as optional or not.
pub(super) open(super) spec fn written_as(name: Seq<char>, optional: bool) -> spec_fn(
    Expr,
) -> bool {
    |x: Expr| x.says matches Says::Field { name: of, optional: is } && of@ == name && is == optional
}

/// Whether a name is listed.
pub open(super) spec fn listed(all: Seq<(String, bool)>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]).0@ == name
}

/// Whether each name is listed once.
pub(super) open(super) spec fn distinct(all: Seq<(String, bool)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < all.len() ==> (#[trigger] all[i]).0@ != (#[trigger] all[j]).0@
}

/// Whether these are fields of an expression, each listed once.
pub open(super) spec fn read_from(of: Expr, all: Seq<(String, bool)>) -> bool {
    &&& distinct(all)
    &&& forall|i: int|
        0 <= i < all.len() ==> anywhere(of, written_as((#[trigger] all[i]).0@, all[i].1))
}

/// Whether an index has one of these fields.
pub(super) open(super) spec fn any_mapped(q: Asked, names: Seq<String>) -> bool {
    exists|i: int| 0 <= i < names.len() && is_mapped(q, #[trigger] names[i]@)
}

/// Whether it is `null` before any event is read: the word, or arithmetic on it.
pub(super) open(super) spec fn null_before(of: Expr) -> bool
    decreases of,
    via null_before_ends
{
    match of.says {
        Says::Null => true,
        Says::Signed { .. } | Says::Math(..) => exists|i: int|
            0 <= i < parts_of(of).len() && null_before(#[trigger] parts_of(of)[i]),
        Says::Call { name, .. } => meaning::conditions::is_arithmetic(name@) && exists|i: int|
            0 <= i < parts_of(of).len() && null_before(#[trigger] parts_of(of)[i]),
        _ => false,
    }
}

#[via_fn]
proof fn null_before_ends(of: Expr) {
    lemma_parts_smaller(of);
}

/// The planner's `null` is the one before any event is read.
pub(super) proof fn lemma_planned_null(of: Expr)
    ensures
        null_before(of) == meaning::conditions::planned_null(of),
    decreases of,
{
    lemma_parts_smaller(of);
    assert forall|i: int| 0 <= i < parts_of(of).len() implies null_before(
        #[trigger] parts_of(of)[i],
    ) == meaning::conditions::planned_null(parts_of(of)[i]) by {
        lemma_planned_null(parts_of(of)[i]);
    }
}

/// The word `null` is planned as `null`, and no other literal is.
pub(super) proof fn lemma_null_written(of: Expr)
    ensures
        literal_in(of) matches Some(w) ==> (meaning::conditions::planned_null(of) <==> w is Null),
        literal_in(of) matches Some(w) ==> (w is Null <==> of.says is Null),
    decreases of,
{
    lemma_parts_smaller(of);
    if let Says::Signed { of: x, .. } = of.says {
        assert(parts_of(of) =~= seq![*x]);
        lemma_null_written(*x);
    }
}

/// What names no field reads none that is mapped.
pub(super) proof fn lemma_no_field(q: Asked, of: Expr)
    requires
        !names_a_field(of),
    ensures
        !mapped_in(q, of),
        !meaning::conditions::optional_beside(q, of),
{
    let mapped = |x: Expr|
        match x.says {
            Says::Field { name, optional } => !optional || is_mapped(q, name@),
            Says::Unnamed(_) => true,
            _ => false,
        };
    assert forall|x: Expr| #[trigger] mapped(x) implies names_a_field(x) by {
        lemma_names(x);
    }
    if mapped_in(q, of) {
        lemma_anywhere_names(of, mapped);
    }
    let beside = |x: Expr|
        meaning::conditions::is_run(x) && meaning::conditions::unmapped_in(q, x) && mapped_in(q, x);
    assert forall|x: Expr| #[trigger] beside(x) implies names_a_field(x) by {
        lemma_anywhere_names(x, mapped);
    }
    if anywhere(of, beside) {
        lemma_anywhere_names(of, beside);
    }
}

/// What has a part that names a field names one.
pub(super) proof fn lemma_anywhere_names(of: Expr, test: spec_fn(Expr) -> bool)
    requires
        anywhere(of, test),
        forall|x: Expr| #[trigger] test(x) ==> names_a_field(x),
    ensures
        names_a_field(of),
    decreases of,
{
    lemma_parts_smaller(of);
    lemma_names(of);
    if !test(of) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], test);
        lemma_anywhere_names(parts_of(of)[i], test);
    }
}

/// Where a part is so by one test, it is so by a weaker one.
pub(super) proof fn lemma_more(of: Expr, test: spec_fn(Expr) -> bool, more: spec_fn(Expr) -> bool)
    requires
        anywhere(of, test),
        forall|x: Expr| #[trigger] test(x) ==> more(x),
    ensures
        anywhere(of, more),
{
    lemma_anywhere_more(of, test, more);
}

// Fields ---------------------------------------------------------------------
proof fn lemma_anywhere_more(of: Expr, test: spec_fn(Expr) -> bool, more: spec_fn(Expr) -> bool)
    requires
        anywhere(of, test),
        forall|x: Expr| #[trigger] test(x) ==> more(x),
    ensures
        anywhere(of, more),
    decreases of,
{
    lemma_parts_smaller(of);
    if !test(of) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], test);
        lemma_anywhere_more(parts_of(of)[i], test, more);
    }
}

pub(super) proof fn lemma_some_names(of: Seq<Expr>)
    ensures
        some_names(of) <==> exists|i: int| 0 <= i < of.len() && names_a_field(#[trigger] of[i]),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_some_names(rest);
        if some_names(rest) {
            let i = choose|i: int| 0 <= i < rest.len() && names_a_field(#[trigger] rest[i]);
            assert(of[i] == rest[i]);
        }
        if exists|i: int| 0 <= i < of.len() && names_a_field(#[trigger] of[i]) {
            let i = choose|i: int| 0 <= i < of.len() && names_a_field(#[trigger] of[i]);
            if i < rest.len() {
                assert(rest[i] == of[i]);
            }
        }
    }
}

proof fn lemma_run_names(of: Seq<(Calc, Expr)>)
    ensures
        run_names(of) <==> exists|i: int| 0 <= i < of.len() && names_a_field(#[trigger] of[i].1),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_run_names(rest);
        if run_names(rest) {
            let i = choose|i: int| 0 <= i < rest.len() && names_a_field(#[trigger] rest[i].1);
            assert(of[i] == rest[i]);
        }
        if exists|i: int| 0 <= i < of.len() && names_a_field(#[trigger] of[i].1) {
            let i = choose|i: int| 0 <= i < of.len() && names_a_field(#[trigger] of[i].1);
            if i < rest.len() {
                assert(rest[i] == of[i]);
            }
        }
    }
}

/// An expression names a field where it is one, or a part of it does.
pub(super) proof fn lemma_names(of: Expr)
    ensures
        names_a_field(of) <==> meaning::values::is_field(of) || exists|i: int|
            0 <= i < parts_of(of).len() && names_a_field(#[trigger] parts_of(of)[i]),
{
    let parts = parts_of(of);
    let some = exists|i: int| 0 <= i < parts.len() && names_a_field(#[trigger] parts[i]);
    match of.says {
        Says::And(all) | Says::Or(all) | Says::Call { args: all, .. } => {
            lemma_some_names(all@);
        },
        Says::Not(x) | Says::Signed { of: x, .. } => {
            assert(parts[0] == *x);
        },
        Says::Compare(a, _, b) => {
            assert(parts[0] == *a);
            assert(parts[1] == *b);
        },
        Says::Among { of: x, values, .. } => {
            lemma_some_names(values@);
            assert(parts[0] == *x);
            if some_names(values@) {
                let i = choose|i: int|
                    0 <= i < values@.len() && names_a_field(#[trigger] values@[i]);
                assert(parts[i + 1] == values@[i]);
            }
            if some && !names_a_field(*x) {
                let i = choose|i: int| 0 <= i < parts.len() && names_a_field(#[trigger] parts[i]);
                assert(parts[i] == values@[i - 1]);
            }
        },
        Says::Math(first, rest) => {
            lemma_run_names(rest@);
            assert(parts[0] == *first);
            if run_names(rest@) {
                let i = choose|i: int| 0 <= i < rest@.len() && names_a_field(#[trigger] rest@[i].1);
                assert(parts[i + 1] == rest@[i].1);
            }
            if some && !names_a_field(*first) {
                let i = choose|i: int| 0 <= i < parts.len() && names_a_field(#[trigger] parts[i]);
                assert(parts[i] == rest@[i - 1].1);
            }
        },
        Says::Lineage { of: Some(events), .. } => {
            if let Some(condition) = events.condition {
                assert(parts[0] == condition);
            }
        },
        _ => {},
    }
}

/// The name of a field that an index has, where one is read.
proof fn lemma_found(q: Asked, of: Expr, test: spec_fn(Expr) -> bool) -> (name: Seq<char>)
    requires
        anywhere(of, test),
        forall|x: Expr| #[trigger]
            test(x) ==> (x.says matches Says::Field { name, .. } && is_mapped(q, name@)),
    ensures
        anywhere(of, named(name)),
        is_mapped(q, name),
    decreases of,
{
    lemma_parts_smaller(of);
    if test(of) {
        field_name(of)
    } else {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], test);
        let name = lemma_found(q, parts_of(of)[i], test);
        name
    }
}

/// Where no field is sure, an index has a field of it where it has one of those
/// it reads.
pub(super) proof fn lemma_unmapped(
    q: Asked,
    of: Expr,
    fields: Seq<(String, bool)>,
    names: Seq<String>,
)
    requires
        !anywhere(of, is_sure()),
        read_from(of, fields),
        forall|name: Seq<char>| #[trigger] anywhere(of, named(name)) ==> listed(fields, name),
        names.len() == fields.len(),
        forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i])@ == fields[i].0@,
    ensures
        mapped_in(q, of) == any_mapped(q, names),
{
    if any_mapped(q, names) {
        let i = choose|i: int| 0 <= i < names.len() && is_mapped(q, #[trigger] names[i]@);
        assert(anywhere(of, written_as(fields[i].0@, fields[i].1)));
        lemma_has_mapped(q, of, written_as(fields[i].0@, fields[i].1));
    }
    if mapped_in(q, of) {
        lemma_mapped_name(q, of);
        let name = choose|name: Seq<char>| #[trigger]
            anywhere(of, named(name)) && is_mapped(q, name);
        assert(listed(fields, name));
        let i = choose|i: int| 0 <= i < fields.len() && (#[trigger] fields[i]).0@ == name;
        assert(names[i]@ == name);
    }
}

/// What reads a field an index has, or a sure one, reads a mapped one.
proof fn lemma_has_mapped(q: Asked, of: Expr, test: spec_fn(Expr) -> bool)
    requires
        anywhere(of, test),
        forall|x: Expr| #[trigger]
            test(x) ==> match x.says {
                Says::Field { name, optional } => !optional || is_mapped(q, name@),
                Says::Unnamed(_) => true,
                _ => false,
            },
    ensures
        mapped_in(q, of),
    decreases of,
{
    lemma_parts_smaller(of);
    if !test(of) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && anywhere(#[trigger] parts_of(of)[i], test);
        lemma_has_mapped(q, parts_of(of)[i], test);
    }
}

pub(super) proof fn lemma_sure_mapped(q: Asked, of: Expr)
    requires
        anywhere(of, is_sure()),
    ensures
        mapped_in(q, of),
{
    lemma_has_mapped(q, of, is_sure());
}

proof fn lemma_mapped_name(q: Asked, of: Expr)
    requires
        mapped_in(q, of),
        !anywhere(of, is_sure()),
    ensures
        exists|name: Seq<char>| #[trigger] anywhere(of, named(name)) && is_mapped(q, name),
    decreases of,
{
    lemma_parts_smaller(of);
    if exists|i: int| 0 <= i < parts_of(of).len() && mapped_in(q, #[trigger] parts_of(of)[i]) {
        let i = choose|i: int|
            0 <= i < parts_of(of).len() && mapped_in(q, #[trigger] parts_of(of)[i]);
        lemma_mapped_name(q, parts_of(of)[i]);
        let name = choose|name: Seq<char>| #[trigger]
            anywhere(parts_of(of)[i], named(name)) && is_mapped(q, name);
        assert(anywhere(of, named(name)));
    } else {
        assert(!is_sure()(of));
        let name = field_name(of);
        assert(named(name)(of));
        assert(anywhere(of, named(name)));
    }
}

proof fn lemma_another(of: Expr, name: Seq<char>)
    requires
        meaning::conditions::two_names(of),
    ensures
        exists|other: Seq<char>| other != name && #[trigger] anywhere(of, named(other)),
{
    let (a, b) = choose|a: Seq<char>, b: Seq<char>|
        a != b && #[trigger] anywhere(of, meaning::conditions::named_by(a)) && #[trigger] anywhere(
            of,
            meaning::conditions::named_by(b),
        );
    lemma_named_by(of, a);
    lemma_named_by(of, b);
    if a != name {
        assert(anywhere(of, named(a)));
    } else {
        assert(anywhere(of, named(b)));
    }
}

/// The meaning's test of a name is that of the fields listed.
proof fn lemma_named_by(of: Expr, name: Seq<char>)
    ensures
        anywhere(of, meaning::conditions::named_by(name)) == anywhere(of, named(name)),
{
    if anywhere(of, meaning::conditions::named_by(name)) {
        lemma_anywhere_more(of, meaning::conditions::named_by(name), named(name));
    }
    if anywhere(of, named(name)) {
        lemma_anywhere_more(of, named(name), meaning::conditions::named_by(name));
    }
}

/// Two names are read exactly when two fields are listed.
proof fn lemma_two_names(of: Expr, all: Seq<(String, bool)>)
    requires
        read_from(of, all),
        forall|name: Seq<char>| #[trigger] anywhere(of, named(name)) ==> listed(all, name),
    ensures
        meaning::conditions::two_names(of) == (all.len() >= 2),
{
    if all.len() >= 2 {
        let (a, b) = (all[0].0@, all[1].0@);
        assert(anywhere(of, written_as(all[0].0@, all[0].1)));
        assert(anywhere(of, written_as(all[1].0@, all[1].1)));
        lemma_anywhere_more(of, written_as(a, all[0].1), named(a));
        lemma_anywhere_more(of, written_as(b, all[1].1), named(b));
        lemma_named_by(of, a);
        lemma_named_by(of, b);
        assert(a != b);
    }
    if meaning::conditions::two_names(of) {
        let (a, b) = choose|a: Seq<char>, b: Seq<char>|
            a != b && #[trigger] anywhere(of, meaning::conditions::named_by(a))
                && #[trigger] anywhere(of, meaning::conditions::named_by(b));
        lemma_named_by(of, a);
        lemma_named_by(of, b);
        let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).0@ == a;
        let j = choose|j: int| 0 <= j < all.len() && (#[trigger] all[j]).0@ == b;
        assert(i != j);
    }
}

proof fn lemma_kept(before: Seq<(String, bool)>, after: Seq<(String, bool)>)
    requires
        after.len() >= before.len(),
        forall|i: int| 0 <= i < before.len() ==> after[i] == #[trigger] before[i],
    ensures
        forall|name: Seq<char>| #[trigger] listed(before, name) ==> listed(after, name),
{
    assert forall|name: Seq<char>| #[trigger] listed(before, name) implies listed(after, name) by {
        let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]).0@ == name;
        assert(after[i] == before[i]);
    }
}

/// The name of a field.
spec fn field_name(of: Expr) -> Seq<char> {
    match of.says {
        Says::Field { name, .. } => name@,
        _ => Seq::empty(),
    }
}

} // verus!
