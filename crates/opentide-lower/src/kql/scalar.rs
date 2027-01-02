//! Expressions: terms and predicates. What is here walks the tree: it reads an
//! expression's parts in their order and hands their terms to the steps of
//! `convert`, `arithmetic`, `compared` and `searched`. A call is walked in
//! `calling`.
//!
//! Verus: pending #5243

use std::rc::Rc;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::among_rows::{lemma_in_rows, lemma_in_rows_unnamed, lemma_in_rows_unread};
#[cfg(verus_keep_ghost)]
use super::called::lemma_own_call;
use super::convert::{self, custom, member, on_row, unset};
use super::element::at_index;
#[cfg(verus_keep_ghost)]
use super::frame::{asks_type, bare_typeof, lemma_a_typed_extract, literal_of};
#[cfg(verus_keep_ghost)]
use super::frame::{
    covered, goes_on, in_rows, is_bool_of, is_column, is_converted, is_listing, is_literal_list,
    is_nothing, is_part, is_rows, is_text_list, is_written_text, known, lemma_a_call,
    lemma_a_choice, lemma_a_json_call, lemma_a_let, lemma_a_member, lemma_a_parameter,
    lemma_a_standing, lemma_a_timed_call, lemma_a_word, lemma_an_element, lemma_as_term,
    lemma_as_test, lemma_chain, lemma_dynamic, lemma_every, lemma_first_term, lemma_in_a_list,
    lemma_in_no_list, lemma_kept, lemma_let_value, lemma_level, lemma_literal, lemma_long_sum,
    lemma_minus, lemma_minus_written, lemma_named, lemma_named_held, lemma_negated,
    lemma_no_relation, lemma_one_more, lemma_one_more_term, lemma_one_of, lemma_placed,
    lemma_ranged, lemma_searched, lemma_some, lemma_two_compared, lemma_unlisted,
    lemma_untold_call, names_list, parts_of, reads_alike, signs_of, tells_compared, tells_listed,
    tells_searched, values_of, walks, walks_each, walks_let, walks_term, walks_terms, walks_test,
};
#[cfg(verus_keep_ghost)]
use super::frame::{lemma_star_apart, lemma_star_placed, lemma_starred, star_read, tells_starred};
#[cfg(verus_keep_ghost)]
use super::meaning::calls::all_values;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, found, loose, own_function};
#[cfg(verus_keep_ghost)]
use super::minus::{is_minus_written, writes_minus};
#[cfg(verus_keep_ghost)]
use super::reparsed::{lemma_read, lemma_read_again, walks_json};
#[cfg(verus_keep_ghost)]
use super::rows::no_constant;
#[cfg(verus_keep_ghost)]
use super::scalars::{
    lemma_goes_then, lemma_read_back, lemma_read_once, lemma_reads_first, lemma_scalar_arm,
    lemma_table_walked, lemma_toscalar, lemma_toscalar_stageless, lemma_toscalar_unnamed,
    lemma_toscalar_unread, reads_texts,
};
#[cfg(verus_keep_ghost)]
use super::scalars::{names_it, reads_first};
use super::searched::{self, TextOp};
#[cfg(verus_keep_ghost)]
use super::searched::{lemma_pattern_unsaid, text_says};
#[cfg(verus_keep_ghost)]
use super::sourced::walks_body;
use super::stands::{is_aggregating, stand_name_of, standing};
use super::tabular::cut::first_of;
use super::texts::or_empty;
#[cfg(verus_keep_ghost)]
use super::texts_held::lemma_reads_texts;
use super::tree::{Argument, Call, Expr, Name, Of, Primary, Says, Set, Stands, Tabular};
use super::types::{Table, Type, type_in};
#[cfg(verus_keep_ghost)]
use super::worded::{walks_typed, walks_word};
#[cfg(verus_keep_ghost)]
use super::wording::Wording;
use super::{
    Held, Kql, arithmetic, calls, choosing, compared, looked_up, reparsed, told_calls, told_times,
    wording,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::under;
use crate::form::{
    Agg, Aggregate, Argument as BoxArgument, Boxed, Constant, Duration, Keys, Plan, Predicate,
    Term, Via, Why,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_json, listed, plainly};
use crate::profile::Profile;
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_read, value_in};
use crate::words::{OnEmpty, Quantor, Truth};
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;

/// What an expression is.
#[verus_verify]
pub(super) enum Expressed {
    Value(Term, Type),
    Test(Predicate),
}

/// The rows an expression reads, and what it may use of them.
#[verus_verify]
pub(super) struct Row<'t> {
    pub(super) columns: &'t [(String, Type)],
    pub(super) open: bool,
    /// The side its columns are on, in a join.
    pub(super) side: Option<&'static str>,
    /// Whether `prev`, `row_number` and their like may stand here.
    ///
    /// Each is a column of its own; with `true`, it reads the rows up to its own.
    pub(super) windows: Option<Vec<(String, Aggregate, bool)>>,
    /// The aggregates found, where they may stand here.
    pub(super) aggregates: Option<super::aggregate::Found>,
    /// In a `search`, where a text alone is looked for in the whole row: whether
    /// by exact case.
    pub(super) search: Option<bool>,
    /// Which of the columns have their lists as they came, where that is known.
    pub(super) copies: Option<&'t super::copies::Copies>,
    /// The aggregate calls that the row holds as columns ([`super::stands`]): of each, the
    /// byte it is written at and its type.
    pub(super) stands: Option<&'t [(usize, Type)]>,
}

#[verus_verify]
impl<'t> Row<'t> {
    #[verus_spec(r =>
        ensures
            r.columns@ == table.columns@,
            r.open == table.open,
            r.side is None,
            r.windows is None,
            r.aggregates is None,
            r.search is None,
            r.stands is None,
    )]
    pub(super) fn of(table: &'t Table) -> Self {
        Self {
            columns: &table.columns,
            open: table.open,
            side: None,
            windows: None,
            aggregates: None,
            search: None,
            copies: Some(&table.copies),
            stands: None,
        }
    }

    #[verus_spec(r =>
        ensures
            is_nothing(r),
    )]
    pub(super) fn nothing() -> Self {
        Self {
            columns: &[],
            open: false,
            side: None,
            windows: None,
            aggregates: None,
            search: None,
            copies: None,
            stands: None,
        }
    }

    /// The type of the column of a name, the first of several.
    #[verus_spec(r =>
        ensures
            r == found(known(self.columns@), name@),
    )]
    pub(super) fn find(&self, name: &str) -> Option<Type> {
        type_in(self.columns, name)
    }
}

#[verus_verify]
impl Expressed {
    /// It, made of a part of the text.
    #[verus_spec(r =>
        ensures
            r is Test == self is Test,
            self matches Expressed::Value(t, ty) ==> (r matches Expressed::Value(u, uy) && uy == ty
                && dressed(u.formal(), t.formal()) && (plainly(t.formal()) ==> plainly(u.formal()))
                && u.const_member() == t.const_member()),
            self matches Expressed::Test(p) ==> (r matches Expressed::Test(o) && dressed(o.formal(), p.formal())),
    )]
    pub(super) fn at(self, at: ByteSpan, via: &[Via]) -> Self {
        match self {
            Self::Value(term, ty) => Self::Value(term.at(at, via), ty),
            Self::Test(test) => Self::Test(test.at(at, via)),
        }
    }

    /// It as a term.
    #[verus_spec(r =>
        ensures
            is_part(self) ==> plainly(r.0.formal()),
            self matches Expressed::Value(t, ty) ==> r == (t, ty),
            self matches Expressed::Test(p) ==> is_bool_of(r.0, p) && r.1 == Type::Bool,
    )]
    fn into_term(self) -> (Term, Type) {
        match self {
            Self::Value(term, ty) => (term, ty),
            Self::Test(test) => (Term::bool(test), Type::Bool),
        }
    }

    /// Whether a module has room for it.
    // unproved(no-promise): a limit; the walk is proved for either answer
    #[verus_verify(external_body)]
    fn fits(&self) -> bool {
        match self {
            Self::Value(term, _) => super::fits(term.draft()),
            Self::Test(test) => super::fits(test.draft()),
        }
    }
}

/// Whether a call is of a function that the query defines.
#[verus_spec(r =>
    ensures
        r == (own_function(*call) is Some),
)]
pub(super) fn is_own(call: &Call) -> bool {
    match &call.stands {
        Stands::Let(one) => matches!(&one.of, Of::Function(_)),
        _ => false,
    }
}

/// Whether each of some arguments is a value.
#[verus_spec(r =>
    ensures
        r == all_values(args@),
)]
fn are_values(args: &[Argument]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] args@[j] is Of,
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if !matches!(&args[i], Argument::Of(_)) {
            proof! { assert(!(args@[i as int] is Of)); }
            return false;
        }
        i += 1;
    }
    true
}

/// The minus of a literal whole number or span, as the constant it is.
#[verus_spec(r =>
    ensures
        match r {
            Some((c, ty)) => is_minus_written(*of, c, ty),
            None => !writes_minus(*of),
        },
)]
fn minus_of_literal(of: &Expr) -> Option<(Constant, Type)> {
    let Says::Literal(literal) = &of.says else {
        return None;
    };
    match &literal.value {
        Some((Constant::Int(n), ty)) if *n != i64::MIN => Some((Constant::Int(-*n), *ty)),
        Some((Constant::Duration(Duration(n)), ty)) if *n != i64::MIN => {
            Some((Constant::Duration(Duration(-*n)), *ty))
        }
        _ => None,
    }
}

/// An operator without the `!` before it.
fn without_bang(written: &str) -> &str {
    written.trim_start_matches('!')
}

/// The type that Kusto converts each element of a list or a table to: the
/// tested value's, and a text beside a value of several types, but with `in`.
/// Beside a guid they stay as they are.
// unproved(pending #5243)
fn element_type(how: &Membership, tested: Type) -> Option<Type> {
    match tested {
        Type::Dyn | Type::Unknown => (!matches!(how, Membership::Among)).then_some(Type::Str),
        other => Some(other),
    }
}

/// Whether `in~` of a value of a type is `in`: its values have no letters.
fn is_caseless(of: Type) -> bool {
    matches!(
        of,
        Type::Int | Type::Long | Type::Real | Type::Bool | Type::Time | Type::Span
    )
}

/// The name that the query writes, from the name of an expansion.
// unproved(no-promise): what a box is called
#[verus_verify(external_body)]
pub(super) fn unlabelled(name: &str) -> &str {
    name.trim_start_matches("let::")
}

/// The text that an expression of a `search` looks for by itself, and whether by
/// exact case.
#[verus_spec(r =>
    ensures
        search is None ==> r is None,
)]
fn alone_in_search(of: &Expr, search: Option<bool>) -> Option<(&str, bool)> {
    let exact = search?;
    let Says::Literal(literal) = &of.says else {
        return None;
    };
    match &literal.value {
        Some((Constant::Text(text), _)) => Some((text, exact)),
        _ => None,
    }
}

/// A text looked for in the whole row.
// unproved(pending #5243)
#[verus_verify(external_body)]
fn found_anywhere(
    s: &Session<'_>,
    row: &Row<'_>,
    text: &str,
    exact: bool,
    at: ByteSpan,
) -> Predicate {
    searched::anywhere(s.profile, text, exact, row.columns, row.open, row.side).at(at, s.via())
}

/// Whether a query may have a `decimal`.
// unproved(no-promise): a guess from the query's text; the proof holds for either answer
#[verus_verify(external_body)]
fn has_decimals(source: &str) -> bool {
    source.contains("decimal")
}

/// What a step that the proof does not cover made, once it is seen to be written as
/// a term is: an object, and not the mark of a whole row. Every term is.
#[verus_spec(r =>
    ensures
        is_part(r),
        is_part(made) ==> r == made,
)]
pub(super) fn as_part(made: Expressed) -> Expressed {
    if let Expressed::Value(term, _) = &made {
        let of = term.draft();
        let is_object = matches!(of.kind, Is::Object(_));
        let is_mark = match under(of, "row") {
            Some(row) => matches!(row.kind, Is::Bool(true)),
            None => false,
        };
        proof! { lemma_json(*of); }
        if !is_object || is_mark {
            return Expressed::Value(Term::constant(Constant::Missing), Type::Unknown);
        }
    }
    made
}

/// Whether the query writes each of these as a literal.
#[verus_spec(r =>
    ensures
        r == (forall|i: int| 0 <= i < of@.len() ==> (#[trigger] of@[i]).says is Literal),
)]
fn are_literals(of: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k]).says is Literal,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !matches!(of[i].says, Says::Literal(_)) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether each of these is a constant text. A list with only such beside a text is
/// compared as it is ([`convert::elements_as`]).
#[verus_spec(r =>
    ensures
        r == (forall|i: int| 0 <= i < of@.len() ==> is_written_text(#[trigger] of@[i])),
)]
fn are_written_texts(of: &[(Term, Type)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> is_written_text(#[trigger] of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let is_text = match of[i].0.as_constant() {
            Some((value, None)) => {
                proof! { lemma_json(*value); }
                matches!(value.kind, Is::Str(_))
            }
            _ => false,
        };
        if !is_text || !matches!(of[i].1, Type::Str) {
            proof! { assert(!is_written_text(of@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// What the numbers of a query stand for, once more.
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
)]
fn given_again(of: &[(usize, Held)]) -> Vec<(usize, Held)> {
    let mut all = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push((
            of[i].0,
            match &of[i].1 {
                Held::Value(term, ty) => Held::Value(term.held_again(), *ty),
                Held::Rows(plan, columns, open, order, copies) => Held::Rows(
                    plan.again(),
                    columns.clone(),
                    *open,
                    order.clone(),
                    copies.clone(),
                ),
            },
        ));
        i += 1;
    }
    all
}

/// The test of a list, of any values.
// unproved(pending #5243)
#[verus_verify(external_body)]
fn listed_any(
    profile: &Profile,
    left: (Term, Type),
    mut values: Vec<(Term, Type)>,
    written: &str,
) -> Predicate {
    let how = membership_of(without_bang(written));
    let any = matches!(how, Membership::Texts(TextOp::Listed, Quantor::Any));
    if any && convert::has_null_among(&values) {
        // `has_any` finds a null in every value, also in one that is null.
        let values = values.into_iter().map(|(value, _)| value).collect();
        return compared::settled(profile, left, values, true).written(written);
    }
    if let Some(to) = element_type(&how, left.1) {
        values = convert::elements_as(profile, values, to);
    }
    // `in~` of what has no letter case is `in`.
    let how = match how {
        Membership::Texts(TextOp::Caseless, _) if is_caseless(left.1) => Membership::Among,
        other => other,
    };
    match how {
        Membership::Texts(op, Quantor::All) if compared::has_run_time_list(&values) => {
            searched::all_found(profile, op, written, &left, values)
        }
        Membership::Texts(op, how) => searched::on_text(profile, op, written, left, values, how),
        Membership::Among | Membership::Unsaid => compared::among(profile, left, values, written),
    }
}

/// The test of texts that the query writes, each by itself or in one list, beside a text.
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        forall|i: int| 0 <= i < values@.len() ==> plainly((#[trigger] values@[i]).0.formal()),
        written@ == "in"@ || written@ == "!in"@ || written@ == "has_any"@ || written@ == "has_all"@,
        left.1 == Type::Str,
    ensures
        tells_listed(profile.says().rows, written@, left, values@, r),
)]
fn listed_texts(
    profile: &Profile,
    left: (Term, Type),
    values: Vec<(Term, Type)>,
    written: &str,
) -> Predicate {
    proof! {
        reveal_strlit("in");
        reveal_strlit("!in");
        reveal_strlit("has_any");
        reveal_strlit("has_all");
    }
    if written == "has_any" {
        return searched::on_text(profile, TextOp::Listed, written, left, values, Quantor::Any);
    }
    if written == "has_all" {
        return searched::on_text(profile, TextOp::Listed, written, left, values, Quantor::All);
    }
    compared::among(profile, left, values, written)
}

/// Whether an operator is one that is said of a list.
#[verus_spec(r =>
    ensures
        r == is_listing(written@),
)]
fn lists(written: &str) -> bool {
    written == "in" || written == "!in" || written == "has_any" || written == "has_all"
}

/// Whether an expression is such an operator with a list that the query writes, a literal each.
#[verus_spec(r =>
    ensures
        r == is_literal_list(*of),
)]
fn lists_literals(of: &Expr) -> bool {
    match &of.says {
        Says::Among(written, _, Set::Listed(all)) => lists(written) && are_literals(all),
        _ => false,
    }
}

/// The test of one `dynamic` value as a list. One of texts alone is compared with a text as it
/// is: none of its elements is converted or left out ([`convert::elements_as`]).
#[verus_spec(r =>
    requires
        plainly(left.0.formal()),
        plainly(list.0.formal()),
        written@ == "in"@ || written@ == "!in"@ || written@ == "has_any"@ || written@ == "has_all"@,
    ensures
        left.1 == Type::Str && is_text_list(list) ==> tells_listed(profile.says().rows, written@, left, seq![list], r),
)]
fn in_list(profile: &Profile, left: (Term, Type), list: (Term, Type), written: &str) -> Predicate {
    let are_texts = matches!(left.1, Type::Str) && holds_texts(&list);
    proof_decl! { let ghost made = list; }
    let mut values = Vec::new();
    values.push(list);
    proof! { assert(values@ =~= seq![made]); }
    if are_texts {
        listed_texts(profile, left, values, written)
    } else {
        listed_any(profile, left, values, written)
    }
}

/// Whether a value is a list that the query writes, of texts alone.
#[verus_spec(r =>
    ensures
        r == is_text_list(*of),
)]
fn holds_texts(of: &(Term, Type)) -> bool {
    let Some((value, None)) = of.0.as_constant() else {
        return false;
    };
    proof! { lemma_json(*value); }
    let Is::List(all) = &value.kind else {
        return false;
    };
    if !matches!(of.1, Type::Dyn) || all.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@.len() > 0,
            of.1 == Type::Dyn,
            get(of.0.formal(), "const"@) == Some(json(*value)),
            !(get(of.0.formal(), "type"@) matches Some(kind) && kind is Str),
            json(*value) == listed(all@),
            forall|k: int| 0 <= k < i ==> (#[trigger] listed(all@)->List_0[k]) is Str,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! {
            lemma_json(all@[i as int]);
            assert(listed(all@)->List_0[i as int] == json(all@[i as int]));
        }
        if !matches!(all[i].kind, Is::Str(_)) {
            proof! {
                lemma_no_text(all@[i as int]);
                assert(!(listed(all@)->List_0[i as int] is Str));
            }
            return false;
        }
        i += 1;
    }
    true
}

verus! {

/// Only a text is a text in the formal definition.
proof fn lemma_no_text(of: opentide_mir::Json)
    requires
        !(of.kind is Str),
    ensures
        !(json(of) is Str),
{
}

} // verus!

/// Whether a name is that of a `let` of a `dynamic(…)`.
#[verus_spec(r =>
    ensures
        r == names_list(*name),
)]
fn names_a_list(name: &Name) -> bool {
    match &name.stands {
        Stands::Let(one) => match &one.of {
            Of::Value(value) => matches!(value.says, Says::Dynamic(_)),
            _ => false,
        },
        _ => false,
    }
}

/// Whether it is `a in (T)` or `a !in (T)` of a table that [`holds_rows`].
#[verus_spec(r =>
    ensures
        r == in_rows(*of, known(row.columns@)),
)]
fn looks_in_rows(of: &Expr, row: &Row<'_>) -> bool {
    match &of.says {
        Says::Among(written, _, Set::Table(table)) => {
            (written.as_str() == "in" || written.as_str() == "!in") && holds_rows(table, row)
        }
        _ => false,
    }
}

/// Whether what the grammar reads as a table has rows, by what the query writes alone: a
/// pipeline with a stage, or the name of a `let` of a table where no column has it.
#[verus_spec(r =>
    ensures
        r == is_rows(known(row.columns@), *of),
)]
fn holds_rows(of: &Tabular, row: &Row<'_>) -> bool {
    if !of.stages.is_empty() {
        return true;
    }
    match &of.source.is {
        Primary::Named(name) => {
            row.find(&name.text).is_none()
                && match &name.stands {
                    Stands::Let(one) => matches!(one.of, Of::Table(_)),
                    _ => false,
                }
        }
        _ => false,
    }
}

/// The type that the values of a list are compared as, beside a value of a type.
#[verus_verify(external_body)]
// unproved(pending #5243): a member of another type
fn looked_for(written: &str, left: Type) -> Option<Type> {
    element_type(&membership_of(without_bang(written)), left)
}

/// The value that `not(…)` negates.
#[verus_spec(r =>
    ensures
        r == (if call.args@.len() == 0 { None } else {
            match call.args@[0] {
                Argument::Of(one) => Some(&one),
                _ => None,
            }
        }),
)]
fn negated_argument(call: &Call) -> Option<&Expr> {
    if call.args.is_empty() {
        return None;
    }
    match &call.args[0] {
        Argument::Of(one) => Some(one),
        _ => None,
    }
}

/// Whether an operator looks for a text within each text of a value: `has`, `contains` and
/// their like.
// unproved(no-decision): which of two walks is taken, and each has the same contract
#[verus_verify(external_body)]
pub(super) fn searches(written: &str) -> bool {
    let plain = without_bang(written);
    plain.starts_with("has") || plain.starts_with("contains")
}

/// What a list operator asks.
enum Membership {
    /// An operator of texts, and how many of the values have to match.
    Texts(TextOp, Quantor),
    /// One that no module says.
    Unsaid,
    /// `in` and `!in`: whether it is one of the values.
    Among,
}

/// What a list operator is, without the `!` before it.
fn membership_of(plain: &str) -> Membership {
    if plain == "has_all" {
        Membership::Texts(TextOp::Listed, Quantor::All)
    } else if plain == "has_any" {
        Membership::Texts(TextOp::Listed, Quantor::Any)
    } else if plain == "in~" {
        Membership::Texts(TextOp::Caseless, Quantor::Any)
    } else if plain == "has_any_ipv4" || plain == "has_any_ipv4_prefix" {
        // Kusto has these as functions only and refuses them as operators, so
        // what one would mean here is not known.
        Membership::Unsaid
    } else {
        Membership::Among
    }
}

#[verus_verify]
impl Kql<'_> {
    /// An expression as a term.
    #[verus_spec(r =>
        ensures
            plainly(r.0.formal()),
            walks_term(*old(self), *old(row), *final(self), *final(row), *of, r),
            of.says is Star ==> star_read(*old(self), *old(row), *final(self), *final(row), Expressed::Value(r.0, r.1)),
        decreases *of, 3nat,
    )]
    pub(super) fn term(&mut self, of: &Expr, row: &mut Row<'_>) -> (Term, Type) {
        let made = self.expr(of, row);
        proof_decl! { let ghost was = made; }
        let r = made.into_term();
        proof! { lemma_as_term(*old(self), *old(row), *self, *row, *of, was, r); }
        r
    }

    /// An expression as a term whose lists are asked for: a column that has them, of a loose
    /// type, is read as the row has it (`held`), for a list of one in it is a list. With
    /// `within`, the lists in its elements are asked for too.
    #[verus_spec(r =>
        ensures
            plainly(r.0.formal()),
            walks_term(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 4nat,
    )]
    pub(super) fn stored(&mut self, of: &Expr, row: &mut Row<'_>, within: bool) -> (Term, Type) {
        let Says::Name(name) = &of.says else {
            return self.term(of, row);
        };
        let found = row.find(name.text.as_str());
        // A name that a table nobody describes may have is a column of it.
        let ty = match found {
            Some(ty) => ty,
            None if row.open && matches!(name.stands, Stands::Nothing) => undeclared(&name.text),
            None => return self.term(of, row),
        };
        if self.is_too_much()
            || self.level >= super::MOST_LEVELS
            || !holds_lists(row, &name.text, ty, within)
        {
            return self.term(of, row);
        }
        let bare = Expressed::Value(Term::held(&name.text, row.side), ty);
        proof! {
            if found is Some {
                lemma_named_held(*self, *row, *of, bare);
            } else {
                lemma_unlisted(*self, *row, *self, *of, bare);
            }
        }
        proof_decl! { let ghost was = bare; }
        let at = self.s.place(of.at);
        let placed = bare.at(at, self.s.via());
        proof! { lemma_placed(*old(self), *old(row), *self, *row, *of, was, placed); }
        proof_decl! { let ghost kept = placed; }
        let r = placed.into_term();
        proof! { lemma_as_term(*old(self), *old(row), *self, *row, *of, kept, r); }
        r
    }

    /// An expression as a term that is compared or converted: a `dynamic` column is read as the
    /// row has it, for a list of one is no text and no number.
    #[verus_spec(r =>
        ensures
            plainly(r.0.formal()),
            walks_term(*old(self), *old(row), *final(self), *final(row), *of, r),
            of.says is Star ==> star_read(*old(self), *old(row), *final(self), *final(row), Expressed::Value(r.0, r.1)),
        decreases *of, 5nat,
    )]
    pub(super) fn compared(&mut self, of: &Expr, row: &mut Row<'_>) -> (Term, Type) {
        if row.find_dyn(of) {
            self.stored(of, row, false)
        } else {
            self.term(of, row)
        }
    }

    /// The value that an operator asks about. A search looks in each text of a list, so a list of
    /// one and its element are alike to it.
    #[verus_spec(r =>
        ensures
            plainly(r.0.formal()),
            walks_term(*old(self), *old(row), *final(self), *final(row), *of, r),
            of.says is Star ==> star_read(*old(self), *old(row), *final(self), *final(row), Expressed::Value(r.0, r.1)),
        decreases *of, 6nat,
    )]
    fn asked_about(&mut self, of: &Expr, written: &str, row: &mut Row<'_>) -> (Term, Type) {
        if searches(written) {
            self.term(of, row)
        } else {
            self.compared(of, row)
        }
    }

    /// An expression as a predicate.
    #[verus_spec(r =>
        ensures
            walks_test(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 3nat,
    )]
    pub(super) fn test(&mut self, of: &Expr, row: &mut Row<'_>) -> Predicate {
        let at = self.s.place(of.at);
        if let Some((text, exact)) = alone_in_search(of, row.search) {
            return found_anywhere(&self.s, row, text, exact, at);
        }
        let made = self.expr(of, row);
        proof_decl! { let ghost was = made; }
        proof_decl! { let ghost mut whole = None::<Term>; }
        let test = match made {
            Expressed::Test(test) => test,
            Expressed::Value(term, ty) => {
                let term = self.converted(term, ty, Type::Bool);
                proof! { whole = Some(term); }
                Predicate::truth(term)
            }
        };
        proof_decl! { let ghost bare = test; }
        let r = test.at(at, self.s.via());
        proof! { lemma_as_test(*old(self), *old(row), *self, *row, *of, was, whole, bare, r); }
        r
    }

    /// An expression, as far as a module has room for it.
    #[verus_spec(r =>
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
            of.says is Star ==> star_read(*old(self), *old(row), *final(self), *final(row), r),
        decreases *of, 2nat,
    )]
    pub(super) fn expr(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        if self.is_too_much() {
            return Expressed::Value(Term::constant(Constant::Missing), Type::Unknown);
        }
        let at = self.s.place(of.at);
        if self.level >= super::MOST_LEVELS {
            self.s.too_large(of.at);
            return self
                .lost(of.at, "an expression this deep")
                .at(at, self.s.via());
        }
        let level = self.level;
        self.level = level + 1;
        proof_decl! { let ghost deeper = *self; }
        let read = self.read(of, row);
        proof_decl! { let ghost (done, read_as) = (*self, read); }
        self.level = level;
        let read = if read.fits() {
            read
        } else {
            self.s.too_large(of.at);
            self.lost(of.at, "an expression this large")
        };
        proof_decl! { let ghost bare = read; }
        let r = read.at(at, self.s.via());
        proof! { lemma_level(*old(self), deeper, *old(row), done, *self, *row, *of, read_as, bare); }
        proof! {
            lemma_placed(*old(self), *old(row), *self, *row, *of, bare, r);
            if of.says is Star {
                lemma_star_placed(*old(self), deeper, *old(row), done, *self, *row, read_as, bare, r);
            }
        }
        r
    }

    /// The expression itself.
    #[verus_spec(r =>
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
            of.says is Star ==> star_read(*old(self), *old(row), *final(self), *final(row), r),
        decreases *of, 1nat,
    )]
    fn read(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        match &of.says {
            Says::All(parts) => {
                let tests = self.tests(parts, row);
                proof_decl! { let ghost made = tests@; }
                let r = Predicate::all(tests);
                proof! { lemma_every(k, row0, *self, *row, *of, made, r); }
                Expressed::Test(r)
            }
            Says::Any(parts) => {
                let tests = self.tests(parts, row);
                proof_decl! { let ghost made = tests@; }
                let r = Predicate::some_of(tests);
                proof! { lemma_some(k, row0, *self, *row, *of, made, r); }
                Expressed::Test(r)
            }
            Says::Not(call) => match negated_argument(call) {
                Some(one) => {
                    let test = self.test(one, row);
                    proof_decl! { let ghost made = test; }
                    let r = Predicate::not(test);
                    proof! { lemma_negated(k, row0, *self, *row, *of, *one, made, r); }
                    Expressed::Test(r)
                }
                None => Expressed::Test(Predicate::literal(Truth::Unknown)),
            },
            // A row that the test of a whole row does not see as Kusto does.
            Says::Compare(_, lhs, _)
                if matches!(lhs.says, Says::Star) && !searched::is_told(row.columns, row.open) =>
            {
                proof! { lemma_star_apart(k, row0, *of); }
                as_part(self.elsewhere(of, row))
            }
            Says::Compare(..) => self.two_compared(of, row),
            Says::Between(..) => self.ranged(of, row),
            Says::Chain(..) => self.chain(of, row),
            Says::Among(..) if lists_literals(of) => self.one_of(of, row),
            Says::Among(..) if looks_in_rows(of, row) => self.in_table(of, row),
            Says::Among(..) => self.in_a_list(of, row),
            Says::Plus(operand) => {
                let (term, ty) = self.term(operand, row);
                proof! { lemma_kept(k, row0, *self, *row, *of, **operand, (term, ty)); }
                Expressed::Value(term, ty)
            }
            Says::Minus(..) => self.minus(of, row),
            Says::Member(..) => self.named_member(of, row),
            Says::Index(..) => self.indexed(of, row),
            Says::Call(..) => self.told_call(of, row),
            Says::Name(name) => {
                let r = self.name(name, row);
                proof! { assert(walks(k, row0, *self, *row, *of, r)); }
                r
            }
            Says::Literal(literal) if literal.value.is_some() => {
                let Some((value, ty)) = &literal.value else {
                    return self.lost(of.at, "a literal");
                };
                let term = Term::constant(value.again());
                proof! {
                    if value_in(*value) is Some {
                        lemma_constant_read(*value, term.formal());
                    }
                    lemma_literal(k, row0, *of, term, *ty);
                }
                Expressed::Value(term, *ty)
            }
            Says::Dynamic(value) => {
                let term = Term::constant(value.again());
                proof! { lemma_dynamic(k, row0, *of, term); }
                Expressed::Value(term, Type::Dyn)
            }
            Says::Star => {
                let term = Term::row();
                Expressed::Value(term, Type::Dyn)
            }
            Says::Scalar(_) => {
                let made = self.toscalar(of, row);
                proof_decl! { let ghost was = made; }
                let r = as_part(made);
                proof! { lemma_scalar_arm(k, row0, *self, *row, *of, was, r); }
                r
            }
            _ => as_part(self.elsewhere(of, row)),
        }
    }

    /// `a == b`, `a has b`.
    #[verus_spec(r =>
        requires
            of.says is Compare,
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    fn two_compared(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Compare(written, lhs, rhs) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        let left = self.asked_about(lhs, written, row);
        proof_decl! { let ghost (k1, row1) = (*self, *row); }
        let right = self.compared(rhs, row);
        proof_decl! { let ghost (k3, row3, was_left, was_right) = (*self, *row, left, right); }
        let made = self.comparison(of.at, written, left, right);
        proof! {
            lemma_two_compared(k, row0, k1, row1, k3, row3, *self, *of, was_left, was_right, made);
        }
        made
    }

    /// `a between (b .. c)`.
    #[verus_spec(r =>
        requires
            of.says is Between,
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    fn ranged(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Between(written, value, from, to) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        let value = self.compared(value, row);
        proof_decl! { let ghost (k1, row1) = (*self, *row); }
        let from = self.compared(from, row);
        proof_decl! { let ghost (k2, row2) = (*self, *row); }
        let to = self.compared(to, row);
        proof_decl! { let ghost (k3, row3, sides) = (*self, *row, (value, from, to)); }
        let written = written.as_str();
        if written != "between" && written != "!between" {
            return self.lost(of.at, written);
        }
        let profile = self.s.followed();
        let r = compared::between(profile, value, from, to, written);
        proof! {
            lemma_ranged(k, row0, k1, row1, k2, row2, k3, row3, *of, sides.0, sides.1, sides.2, r);
        }
        Expressed::Test(r)
    }

    /// `-a`.
    #[verus_spec(r =>
        requires
            of.says is Minus,
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    fn minus(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Minus(operand) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        if let Some((value, ty)) = minus_of_literal(operand) {
            proof_decl! { let ghost c = value; }
            let term = Term::constant(value);
            proof! {
                lemma_constant_read(c, term.formal());
                lemma_minus_written(k, row0, *of, **operand, c, term, ty);
            }
            return Expressed::Value(term, ty);
        }
        let (term, ty) = self.compared(operand, row);
        proof_decl! { let ghost made = (term, ty); }
        let (term, ty) = convert::negative(self.s.followed(), term, ty);
        proof! { lemma_minus(k, row0, *self, *row, *of, **operand, made, (term, ty)); }
        Expressed::Value(term, ty)
    }

    /// A call that its name and its values decide ([`told_calls`](super::told_calls) and
    /// [`told_times`](super::told_times)); any other by [`Kql::elsewhere`].
    #[verus_spec(r =>
        requires
            of.says is Call,
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn told_call(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Call(call) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        let name = call.name.as_str();
        if is_own(call) {
            let r = self.function(name, call, row);
            proof! { lemma_own_call(k, row0, *self, *row, *of, *call, r); }
            return r;
        }
        // An aggregate of a grouped row is read from the column that it stands as.
        #[expect(
            clippy::collapsible_if,
            reason = "Verus has no `let` in a longer condition"
        )]
        if let Some(list) = row.stands {
            if is_aggregating(name) {
                let r = match standing(list, call.at.start) {
                    Some(ty) => {
                        Expressed::Value(Term::field(&stand_name_of(ty, call.at.start), None), ty)
                    }
                    None => self.lost(of.at, "an expression"),
                };
                proof! { lemma_a_standing(k, row0, *self, *of, *call, r); }
                return r;
            }
        }
        let profile = self.s.followed();
        let plain = row.aggregates.is_none() && !is_own(call) && are_values(&call.args);
        if plain && looked_up::is_lookup(call) {
            return self.look_up(of, call, row);
        }
        let choice = if plain {
            choosing::choice_of(name, call.args.len())
        } else {
            None
        };
        if let Some(choice) = choice {
            let r = self.choose(choice, &call.args, row);
            proof! { lemma_a_choice(k, row0, *self, *row, *of, *call, choice, r); }
            return r;
        }
        let timed = if plain {
            told_times::timed_of(name, &call.args)
        } else {
            None
        };
        if let Some(timed) = timed {
            let all = self.arguments(name, &call.args, row);
            proof_decl! { let ghost made = all@; }
            let r = told_times::called(profile, timed, name, all);
            proof! { lemma_a_timed_call(k, row0, *self, *row, *of, *call, timed, made, r); }
            return Expressed::Value(r.0, r.1);
        }
        let word = if plain {
            wording::wording_of(name, call.args.len())
        } else {
            None
        };
        if let Some(word) = word {
            let r = self.word(word, name, &call.args, row);
            proof! { lemma_a_word(k, row0, *self, *row, *of, *call, word, r); }
            return r;
        }
        let typed = if plain { type_asked(call) } else { None };
        if let Some(to) = typed {
            let r = self.extracted_as(name, &call.args, to, row);
            proof! {
                let (inner, term) = choose|inner: Expressed, term: Term| {
                    &&& r == Expressed::Value(term, to)
                    &&& walks_typed(k, row0, *self, *row, values_of(call.args@).take(3), to,
                        inner, term)
                };
                lemma_a_typed_extract(k, row0, *self, *row, *of, *call, to, inner, term);
            }
            return r;
        }
        #[expect(
            clippy::collapsible_if,
            reason = "Verus has no `let` in a longer condition"
        )]
        if plain && call.args.len() == 1 && calls::reads_json(name) {
            if let Argument::Of(value) = &call.args[0] {
                let r = self.json_of(value, row);
                proof! { lemma_a_json_call(k, row0, *self, *row, *of, *call, *value, r); }
                return Expressed::Value(r.0, r.1);
            }
        }
        let way = if plain {
            told_calls::way_of(profile, name, call.args.len())
        } else {
            None
        };
        let Some(way) = way else {
            let r = as_part(self.elsewhere(of, row));
            proof! { lemma_untold_call(k, row0, *self, *row, *of, *call, r); }
            return r;
        };
        let all = self.arguments(name, &call.args, row);
        proof_decl! { let ghost made = all@; }
        let r = told_calls::called(profile, way, name, all);
        proof! { lemma_a_call(k, row0, *self, *row, *of, *call, made, r); }
        Expressed::Value(r.0, r.1)
    }

    /// `parse_json(x)`. Only a text is read: a `dynamic` value stays what it is, a text in it
    /// too. `parse_json(tostring(x))` is written for a value that may be a text, the way through
    /// one changes nothing else.
    #[verus_spec(r =>
        ensures
            plainly(r.0.formal()),
            walks_json(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 5nat,
    )]
    pub(super) fn json_of(&mut self, of: &Expr, row: &mut Row<'_>) -> (Term, Type) {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        if let Some(inner) = reparsed::written_as_text(of) {
            let (term, ty) = self.term(inner, row);
            proof_decl! { let ghost made = (term, ty); }
            if ty.is_loose() {
                let r = reparsed::again(self.s.followed(), term);
                proof! { lemma_read_again(k, row0, *self, *row, *of, *inner, made, r); }
                return (r, Type::Dyn);
            }
            proof! { assert(walks_term(k, row0, *self, *row, *inner, made)); }
        }
        proof_decl! { let ghost k1 = *self; let ghost row1 = *row; }
        let (term, ty) = if row.find_dyn(of) {
            self.stored(of, row, true)
        } else {
            self.term(of, row)
        };
        proof_decl! { let ghost made = (term, ty); }
        let r = match ty {
            Type::Dyn => term,
            Type::Str => reparsed::read(self.s.followed(), term),
            _ => {
                let text = self.converted(term, ty, Type::Str);
                reparsed::read(self.s.followed(), text)
            }
        };
        proof! { lemma_read(k, row0, k1, row1, *self, *row, *of, made, r); }
        (r, Type::Dyn)
    }

    /// The values of a call as terms, in their order.
    #[verus_spec(r =>
        requires
            all_values(of@),
        ensures
            r@.len() == of@.len(),
            forall|i: int| 0 <= i < r@.len() ==> plainly((#[trigger] r@[i]).0.formal()),
            walks_terms(*old(self), *old(row), *final(self), *final(row), values_of(of@), r@),
        decreases of@, 0nat,
    )]
    pub(super) fn arguments(
        &mut self,
        name: &str,
        of: &[Argument],
        row: &mut Row<'_>,
    ) -> Vec<(Term, Type)> {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; let ghost parts = values_of(of@); }
        let mut all: Vec<(Term, Type)> = Vec::with_capacity(of.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                all_values(of@),
                parts == values_of(of@),
                all@.len() == i,
                forall|j: int| 0 <= j < all@.len() ==> plainly((#[trigger] all@[j]).0.formal()),
                walks_terms(k, row0, *self, *row, parts.take(i as int), all@),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! { let ghost (k1, row1, made) = (*self, *row, all@); }
            proof! { assert(of@[i as int] is Of); }
            let one = match &of[i] {
                Argument::Of(value) => {
                    if reads_stored(name, i) {
                        self.stored(value, row, !looks(name, i))
                    } else {
                        self.compared(value, row)
                    }
                }
                // Every argument is a value.
                _ => return all,
            };
            all.push(one);
            proof! {
                assert(of@[i as int] is Of);
                lemma_one_more_term(k, row0, k1, row1, *self, *row, parts, i as int, made, one);
                assert(made.push(one) =~= all@);
            }
            i += 1;
        }
        proof! { assert(parts.take(i as int) =~= parts); }
        all
    }

    /// `a.b`.
    #[verus_spec(r =>
        requires
            of.says is Member,
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    fn named_member(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Member(object, name) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        // The member's own lists are asked for, which those of the object hold.
        let (term, ty) = if row.find_dyn(object) {
            self.stored(object, row, true)
        } else {
            self.term(object, row)
        };
        proof_decl! { let ghost made = (term, ty); }
        let object_as_any = self.converted(term, ty, Type::Dyn);
        let text = Term::text(name);
        let r = member(object_as_any, text);
        proof! { lemma_a_member(k, row0, *self, *row, *of, **object, made, (object_as_any, text, r)); }
        Expressed::Value(r, Type::Dyn)
    }

    /// `a[b]`.
    #[verus_spec(r =>
        requires
            of.says is Index,
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    fn indexed(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Index(object, index) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        proof_decl! { let ghost parts = seq![**object, **index]; }
        let (term, ty) = self.stored(object, row, true);
        proof_decl! {
            let ghost (k1, row1) = (*self, *row);
            let ghost one = (term, ty);
        }
        proof! { lemma_first_term(k, row0, k1, row1, parts, seq![one]); }
        let at = self.term(index, row);
        proof_decl! { let ghost made = (one, at); }
        proof! {
            lemma_one_more_term(k, row0, k1, row1, *self, *row, parts, 1, seq![one], at);
            assert(seq![one].push(at) =~= seq![one, at]);
            assert(parts.take(2) =~= parts);
        }
        let object_as_any = self.converted(term, ty, Type::Dyn);
        let r = at_index(self.s.followed(), object_as_any, at);
        proof! { lemma_an_element(k, row0, *self, *row, *of, made.0, made.1, object_as_any, r); }
        Expressed::Value(r, Type::Dyn)
    }

    /// `a + b - c`, `a * b / c`, from the left.
    #[verus_spec(r =>
        requires
            of.says is Chain,
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    fn chain(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Chain(first, rest) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        proof_decl! { let ghost parts = parts_of(*of); }
        let one = self.compared(first, row);
        let mut all = vec![one];
        let mut signs = Vec::with_capacity(rest.len());
        let mut i = 0;
        proof! { lemma_first_term(k, row0, *self, *row, parts, all@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= rest@.len(),
                of.says matches Says::Chain(a, b) && a == *first && b == *rest,
                parts == parts_of(*of),
                all@.len() == i + 1,
                forall|j: int| 0 <= j < all@.len() ==> plainly((#[trigger] all@[j]).0.formal()),
                signs@ =~= signs_of(*of).take(i as int),
                walks_terms(k, row0, *self, *row, parts.take(i + 1), all@),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() {
            proof_decl! { let ghost (k1, row1, made) = (*self, *row, all@); }
            proof! { assert(rest@[i as int].1 == parts[i + 1]); }
            let one = self.compared(&rest[i].1, row);
            all.push(one);
            signs.push(rest[i].0);
            proof! { lemma_one_more_term(k, row0, k1, row1, *self, *row, parts, i + 1, made, one); }
            i += 1;
        }
        proof! {
            assert(parts.take(i + 1) =~= parts);
            assert(signs@ =~= signs_of(*of));
        }
        let profile = self.s.followed();
        if arithmetic::is_long_sum(&all, &signs) {
            proof_decl! { let ghost made = all@; }
            let (term, ty) = arithmetic::in_pairs(profile, all);
            let r = as_part(Expressed::Value(term, ty));
            proof! { lemma_long_sum(k, row0, *self, *row, *of, made, r); }
            return r;
        }
        proof_decl! { let ghost made = all@; }
        let r = arithmetic::from_left(profile, all, &signs);
        proof! { lemma_chain(k, row0, *self, *row, *of, made, r); }
        Expressed::Value(r.0, r.1)
    }

    /// `a in (b, c)`, `a has_any (b, c)`, where the query writes each as a literal; any other list
    /// by [`Kql::in_a_list`].
    #[verus_spec(r =>
        requires
            is_literal_list(*of),
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    fn one_of(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Among(written, lhs, set) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        let written = written.as_str();
        let Set::Listed(listed) = set else {
            return self.lost(of.at, "an expression");
        };
        let left = self.asked_about(lhs, written, row);
        proof_decl! { let ghost (k1, row1) = (*self, *row); }
        let values = self.values(listed, row);
        proof_decl! { let ghost (was, made) = (left, values@); }
        let profile = self.s.followed();
        let r = if matches!(left.1, Type::Str) && are_written_texts(&values) {
            listed_texts(profile, left, values, written)
        } else {
            listed_any(profile, left, values, written)
        };
        proof! { lemma_one_of(k, row0, k1, row1, *self, *row, *of, was, made, r); }
        Expressed::Test(r)
    }

    /// `a in (l)`, `a has_any (l)`, where a `let` names `l` as a `dynamic(…)`, or where that
    /// stands in its place; any other list by [`Kql::elsewhere`].
    #[verus_spec(r =>
        requires
            of.says is Among,
            !is_literal_list(*of),
            !in_rows(*of, known(old(row).columns@)),
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    fn in_a_list(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let Says::Among(written, lhs, set) = &of.says else {
            return self.lost(of.at, "an expression");
        };
        let written = written.as_str();
        if lists(written) {
            match set {
                Set::Listed(all) if all.len() == 1 && matches!(all[0].says, Says::Dynamic(_)) => {
                    let left = self.asked_about(lhs, written, row);
                    proof_decl! { let ghost (k1, row1) = (*self, *row); }
                    let list = self.term(&all[0], row);
                    proof_decl! { let ghost (was, made) = (left, list); }
                    let r = in_list(self.s.followed(), left, list, written);
                    proof! {
                        lemma_in_a_list(k, row0, k1, row1, *self, *row, *of, all@[0], was, made, r);
                    }
                    return Expressed::Test(r);
                }
                Set::Table(table) => match &table.source.is {
                    Primary::Named(name) if table.stages.is_empty() && names_a_list(name) => {
                        let left = self.asked_about(lhs, written, row);
                        proof_decl! { let ghost (k1, row1) = (*self, *row); }
                        let list = self.named(name, row);
                        proof_decl! {
                            let ghost (was, made) = (left, list);
                            let ghost one = Expr { at: of.at, outer: of.outer, says: Says::Name(*name) };
                        }
                        let r = in_list(self.s.followed(), left, list, written);
                        proof! {
                            assert(walks_term(k1, row1, *self, *row, one, made));
                            lemma_in_a_list(k, row0, k1, row1, *self, *row, *of, one, was, made, r);
                        }
                        return Expressed::Test(r);
                    }
                    _ => {}
                },
                Set::Listed(_) => {}
            }
        }
        let r = as_part(self.elsewhere(of, row));
        proof! { lemma_in_no_list(k, row0, *self, *row, *of, r); }
        r
    }

    /// What a name stands for, as a term.
    #[verus_spec(r =>
        ensures
            plainly(r.0.formal()),
            forall|e: Expr| e.says == Says::Name(*of) ==> #[trigger] walks_term(*old(self), *row, *final(self), *row, e, r),
        decreases *of, 5nat,
    )]
    fn named(&mut self, of: &Name, row: &Row<'_>) -> (Term, Type) {
        proof_decl! { let ghost k = *self; }
        let made = self.name(of, row);
        proof_decl! { let ghost was = made; }
        let r = made.into_term();
        proof! {
            assert forall|e: Expr| e.says == Says::Name(*of) implies #[trigger] walks_term(k, *row, *self, *row, e, r) by {
                assert(walks(k, *row, *self, *row, e, was));
                lemma_as_term(k, *row, *self, *row, e, was, r);
            }
        }
        r
    }

    /// Several expressions as terms, in their order.
    #[verus_spec(r =>
        ensures
            forall|i: int| 0 <= i < r@.len() ==> plainly((#[trigger] r@[i]).0.formal()),
            walks_terms(*old(self), *old(row), *final(self), *final(row), of@, r@),
        decreases of@, 0nat,
    )]
    pub(super) fn values(&mut self, of: &[Expr], row: &mut Row<'_>) -> Vec<(Term, Type)> {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let mut all: Vec<(Term, Type)> = Vec::with_capacity(of.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                forall|j: int| 0 <= j < all@.len() ==> plainly((#[trigger] all@[j]).0.formal()),
                walks_terms(k, row0, *self, *row, of@.take(i as int), all@),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! { let ghost (k1, row1, made) = (*self, *row, all@); }
            let one = self.term(&of[i], row);
            all.push(one);
            proof! {
                lemma_one_more_term(k, row0, k1, row1, *self, *row, of@, i as int, made, one);
                assert(made.push(one) =~= all@);
            }
            i += 1;
        }
        proof! { assert(of@.take(i as int) =~= of@); }
        all
    }

    /// The tests of several expressions, in their order.
    #[verus_spec(r =>
        ensures
            walks_each(*old(self), *old(row), *final(self), *final(row), of@, r@),
        decreases of@, 0nat,
    )]
    fn tests(&mut self, of: &[Expr], row: &mut Row<'_>) -> Vec<Predicate> {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        let mut tests = Vec::with_capacity(of.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                walks_each(k, row0, *self, *row, of@.take(i as int), tests@),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! { let ghost (k1, row1, made) = (*self, *row, tests@); }
            let one = self.test(&of[i], row);
            tests.push(one);
            proof! {
                lemma_one_more(k, row0, k1, row1, *self, *row, of@, i as int, made, one);
                assert(made.push(one) =~= tests@);
            }
            i += 1;
        }
        proof! { assert(of@.take(i as int) =~= of@); }
        tests
    }

    /// `a == b`, `a has b`, of two sides that are read.
    #[verus_spec(r =>
        requires
            plainly(left.0.formal()),
            plainly(right.0.formal()),
        ensures
            is_part(r),
            tells_compared(*old(self), *final(self), written@, left, right, r),
            tells_searched(*old(self), *final(self), written@, left, right, r),
            tells_starred(*old(self), written@, left, right, r),
    )]
    fn comparison(
        &mut self,
        at: ByteSpan,
        written: &str,
        left: (Term, Type),
        right: (Term, Type),
    ) -> Expressed {
        let profile = self.s.followed();
        proof! { lemma_no_relation(written@); }
        if let Some(how) = compared::relation(written, on_row(&left.0)) {
            // A `decimal` is typed as a real, and Kusto writes `5` where a real is
            // `5.0`: in a query with one, a text beside a real is a box.
            let real_at_text = matches!((left.1, right.1), (Type::Str, Type::Real));
            let right = if real_at_text && has_decimals(self.source) {
                (calls::untold_text(right.0), Type::Str)
            } else {
                right
            };
            let test = compared::related(profile, how, left, right, written);
            return Expressed::Test(test);
        }
        as_part(self.text_comparison(at, written, left, right))
    }

    /// `a has b`, `a =~ b`.
    #[verus_spec(r =>
        requires
            plainly(left.0.formal()),
            plainly(right.0.formal()),
        ensures
            goes_on(*old(self), *final(self)),
            tells_searched(*old(self), *final(self), written@, left, right, r),
            tells_starred(*old(self), written@, left, right, r),
    )]
    fn text_comparison(
        &mut self,
        at: ByteSpan,
        written: &str,
        left: (Term, Type),
        right: (Term, Type),
    ) -> Expressed {
        let Some(op) = searched::written_op(written) else {
            return self.lost(at, written);
        };
        let profile = self.s.followed();
        proof_decl! { let ghost (was, value) = (left, right); }
        let values = vec![right];
        let test = if on_row(&left.0) {
            searched::row_text(profile, op, written, left, values)
        } else {
            searched::on_text(profile, op, written, left, values, Quantor::Any)
        };
        proof! {
            if written@ != "matches regex"@ {
                assert(text_says(profile.says().rows, op, written@, was, value, test));
            }
            if get(was.0.formal(), "row"@) is Some {
                lemma_pattern_unsaid(profile.says().rows, was, value.0, test);
            }
            lemma_searched(*old(self), *self, op, written@, was, value, test);
            lemma_starred(*old(self), op, written@, was, value, test);
        }
        Expressed::Test(test)
    }

    /// An expression nobody lowers: a box over the whole row. Its type is not
    /// known, so `parse_json` of it has to read a text.
    #[verus_spec(r =>
        ensures
            is_part(r),
            goes_on(*old(self), *final(self)),
            final(self).s.large() == old(self).s.large(),
    )]
    pub(super) fn lost(&mut self, at: ByteSpan, name: &str) -> Expressed {
        let mut of = self.whole_text(at);
        of.push(BoxArgument::Row);
        Expressed::Value(
            Term::boxed(Boxed::new(name, Why::Unsupported, of)),
            Type::Unknown,
        )
    }

    /// What a name stands for: a column first, as Kusto reads it, then a `let`.
    #[verus_spec(r =>
        ensures
            is_part(r),
            forall|e: Expr| e.says == Says::Name(*of) ==> #[trigger] walks(*old(self), *row, *final(self), *row, e, r),
        decreases *of, 4nat,
    )]
    fn name(&mut self, of: &Name, row: &Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; }
        let name = of.text.as_str();
        if let Some(ty) = row.find(name) {
            let r = Expressed::Value(Term::field(name, row.side), ty);
            proof! {
                assert forall|e: Expr| e.says == Says::Name(*of) implies #[trigger] walks(k, *row, *self, *row, e, r) by {
                    lemma_named(k, *row, *self, e, r);
                }
            }
            return r;
        }
        let bound = match &of.stands {
            Stands::Let(one) => match &one.of {
                Of::Value(value) => Some((one.at, value)),
                _ => None,
            },
            _ => None,
        };
        if let Some((written_at, value)) = bound {
            self.uses(written_at);
            // `let T = SigninLogs;` is a table: the parser cannot know.
            let r = self.expansion(&convert::joined_name("let", name), name, value, of.at);
            proof! {
                assert forall|e: Expr| e.says == Says::Name(*of) implies #[trigger] walks(k, *row, *self, *row, e, r) by {
                    lemma_a_let(k, *row, *self, e, *value, r);
                }
            }
            return r;
        }
        let given = match &of.stands {
            Stands::Given(number) => match self.held(*number) {
                Some(Held::Value(term, ty)) => Some((term.held_again(), *ty)),
                _ => None,
            },
            _ => None,
        };
        if let Some((term, ty)) = given {
            self.takes_all_of(term.draft());
            let r = as_part(Expressed::Value(term, ty));
            proof! {
                assert forall|e: Expr| e.says == Says::Name(*of) implies #[trigger] walks(k, *row, *self, *row, e, r) by {
                    lemma_a_parameter(k, *row, *self, e, term, ty, r);
                }
            }
            return r;
        }
        let r = as_part(self.unlisted(of, row));
        proof! {
            assert forall|e: Expr| e.says == Says::Name(*of) implies #[trigger] walks(k, *row, *self, *row, e, r) by {
                lemma_unlisted(k, *row, *self, e, r);
            }
        }
        r
    }

    /// The value of a `let`, or of a function's body, as an expansion with a label, or a box
    /// where there are too many.
    #[verus_spec(r =>
        ensures
            is_part(r),
            walks_let(*old(self), *final(self), *value, r),
        decreases *value, 5nat,
    )]
    pub(super) fn expansion(
        &mut self,
        label: &str,
        name: &str,
        value: &Expr,
        at: ByteSpan,
    ) -> Expressed {
        proof_decl! { let ghost k = *self; }
        if !self.may_expand() {
            self.s.too_large(at);
            return self.undefined(unlabelled(name), at);
        }
        self.enter(label, at);
        proof_decl! { let ghost inside = *self; }
        let mut nothing = Row::nothing();
        proof_decl! { let ghost row0 = nothing; }
        let made = self.expr(value, &mut nothing);
        proof_decl! { let ghost done = *self; }
        self.s.leave();
        self.takes_value(&made);
        proof! { lemma_let_value(k, inside, row0, done, nothing, *self, *value, made); }
        made
    }

    /// Counts what an expansion made, as every part of it stands in the module.
    #[verus_spec(
        ensures
            final(self).work >= old(self).work,
            final(self).s == old(self).s,
            reads_alike(*old(self), *final(self)),
    )]
    pub(super) fn takes_value(&mut self, made: &Expressed) {
        self.takes_all_of(match made {
            Expressed::Value(term, _) => term.draft(),
            Expressed::Test(test) => test.draft(),
        });
    }

    /// What is made from here to `leave` is what a name of the query stands for.
    #[verus_spec(
        ensures
            final(self).s.follows() == old(self).s.follows(),
            final(self).s.large() == old(self).s.large(),
            final(self).s.named() == old(self).s.named(),
            final(self).work == old(self).work,
            reads_alike(*old(self), *final(self)),
    )]
    pub(super) fn enter(&mut self, name: &str, at: ByteSpan) {
        self.s.enter(name, at, "query");
    }

    /// A name of the query that is not lowered: a box with its definition.
    #[verus_spec(r =>
        ensures
            is_part(r),
            goes_on(*old(self), *final(self)),
            final(self).s == old(self).s,
    )]
    pub(super) fn undefined(&mut self, name: &str, at: ByteSpan) -> Expressed {
        let mut of = self.called(at);
        let mut definitions = self.definitions(name, at.start);
        of.append(&mut definitions);
        of.push(BoxArgument::Row);
        let of = Boxed::new(name, Why::Unsupported, of);
        let of = Term::boxed(of).at(self.s.place(at), self.s.via());
        Expressed::Value(of, Type::Unknown)
    }

    /// A value as another type, as the profile's row of the pair says.
    #[verus_spec(r =>
        requires
            plainly(term.formal()),
        ensures
            *final(self) == *old(self),
            is_converted(old(self).s.follows().says().rows, term, from, to, r),
    )]
    pub(super) fn converted(&mut self, term: Term, from: Type, to: Type) -> Term {
        convert::converted(self.s.followed(), term, from, to)
    }
}

/// The type that a call of `extract` asks for, where the walk reads it: a literal pattern
/// and number, and `typeof` of a name, none of `typeof` and the name in parentheses.
#[verus_spec(r =>
    ensures
        r is Some == asks_type(*call),
        r matches Some(to) ==> bare_typeof(call.args@[3]) == Some(to),
)]
fn type_asked(call: &Call) -> Option<Type> {
    if call.name.as_str() != "extract" || call.args.len() != 4 {
        return None;
    }
    let Argument::Of(pattern) = &call.args[0] else {
        return None;
    };
    let Argument::Of(number) = &call.args[1] else {
        return None;
    };
    let Argument::Of(asked) = &call.args[3] else {
        return None;
    };
    if !is_literal_of(pattern, false) || !is_literal_of(number, true) {
        return None;
    }
    if asked.at.start != asked.outer.start || asked.at.end != asked.outer.end {
        return None;
    }
    let Says::Call(inner) = &asked.says else {
        return None;
    };
    if inner.name.as_str() != "typeof" || inner.args.len() != 1 {
        return None;
    }
    let Argument::Of(named) = &inner.args[0] else {
        return None;
    };
    if named.at.start != named.outer.start || named.at.end != named.outer.end {
        return None;
    }
    let Says::Name(name) = &named.says else {
        return None;
    };
    let to = Type::asked(name.text.as_str());
    if matches!(to, Type::Unknown) {
        return None;
    }
    Some(to)
}

/// Whether an expression is a literal: of a whole number, or else of a `string`.
#[verus_spec(r =>
    ensures
        r == if whole {
            literal_of(Argument::Of(*of), Type::Long) || literal_of(Argument::Of(*of), Type::Int)
        } else {
            literal_of(Argument::Of(*of), Type::Str)
        },
)]
fn is_literal_of(of: &Expr, whole: bool) -> bool {
    let Says::Literal(literal) = &of.says else {
        return false;
    };
    let Some((_, ty)) = &literal.value else {
        return false;
    };
    if whole {
        matches!(ty, Type::Long | Type::Int)
    } else {
        matches!(ty, Type::Str)
    }
}

impl Kql<'_> {
    /// An expression as a term of a type.
    pub(super) fn typed(&mut self, of: &Expr, to: Type, row: &mut Row<'_>) -> Term {
        let (term, ty) = self.term(of, row);
        self.converted(term, ty, to)
    }

    /// An expression that the proof does not cover yet.
    // unproved(pending #5243)
    #[verus_verify(external_body)]
    fn elsewhere(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        eprintln!("UNCOV expr {} ::: {}", match &of.says { Says::Among(..)=>"among".to_owned(),Says::Side(..)=>"side".to_owned(),Says::Call(c)=>format!("call {}",c.name),Says::Scalar(_)=>"toscalar".to_owned(),Says::Star=>"star".to_owned(),Says::Compare(w,..)=>format!("compare {w}"),Says::Unread(n)=>format!("unread {n}"),_=>"other".to_owned()}, of.at.start);
        match &of.says {
            Says::Among(written, lhs, set) => self.membership(of.at, written, lhs, set, row),
            // `$left.a` is of a join's `on`, which reads its pairs itself.
            // Anywhere else nothing has a left or a right.
            Says::Side(..) => self.lost(of.at, "."),
            Says::Call(call) => self.call(call, row),
            Says::Scalar(_) => self.toscalar(of, row),
            Says::Star => Expressed::Value(Term::row(), Type::Dyn),
            // `read` sends the comparisons of `*` here.
            Says::Compare(written, lhs, rhs) => self.starred(of.at, written, lhs, rhs, row),
            Says::Unread(name) => self.lost(of.at, name),
            Says::Literal(_) => self.lost(of.at, "a literal"),
            // `read` reads these.
            Says::All(_)
            | Says::Any(_)
            | Says::Not(_)
            | Says::Between(..)
            | Says::Chain(..)
            | Says::Plus(_)
            | Says::Minus(_)
            | Says::Member(..)
            | Says::Index(..)
            | Says::Dynamic(_)
            | Says::Name(_) => self.lost(of.at, "an expression"),
        }
    }

    /// `* has b` and its like: a test of the columns of the row. A relation
    /// that Kusto refuses of `*` is lowered as of any other term.
    // unproved(pending #5243): a search of the row is said of nothing yet.
    fn starred(
        &mut self,
        at: ByteSpan,
        written: &str,
        lhs: &Expr,
        rhs: &Expr,
        row: &mut Row<'_>,
    ) -> Expressed {
        let left = self.asked_about(lhs, written, row);
        let right = self.term(rhs, row);
        match searched::written_op(written) {
            Some(op) if compared::relation(written, true).is_none() => {
                let values = vec![right];
                let profile = self.s.followed();
                Expressed::Test(searched::starred(
                    profile,
                    op,
                    written,
                    left,
                    (row.columns, row.open, row.side),
                    values,
                ))
            }
            _ => self.comparison(at, written, left, right),
        }
    }

    /// What a name that no column has stands for.
    // unproved(pending #5243)
    #[verus_verify(external_body)]
    fn unlisted(&mut self, of: &Name, row: &Row<'_>) -> Expressed {
        let name = of.text.as_str();
        match &of.stands {
            // `name` reads what is a value.
            Stands::Given(_) => self.table_value(of),
            Stands::Let(one) => match &one.of {
                // `name` reads it.
                Of::Value(_) => self.lost(of.at, name),
                Of::Table(_) => self.table_value(of),
                Of::Function(_) => {
                    let call = Call::bare(name, of.at, &of.stands);
                    self.function(name, &call, row)
                }
                Of::Unset(ty) => Expressed::Value(unset(&one.name), *ty),
            },
            Stands::Nothing => {
                let ty = if row.open {
                    custom(name)
                } else {
                    Type::Unknown
                };
                Expressed::Value(Term::field(name, row.side), ty)
            }
        }
    }

    /// `a in (…)`, `a has_any (…)`.
    fn membership(
        &mut self,
        at: ByteSpan,
        written: &str,
        lhs: &Expr,
        set: &Set,
        row: &mut Row<'_>,
    ) -> Expressed {
        let left = self.asked_about(lhs, written, row);
        let how = membership_of(without_bang(written));
        let values = self.set(set, element_type(&how, left.1), row);
        if matches!(how, Membership::Unsaid) {
            return self.lost(at, written);
        }
        Expressed::Test(listed_any(self.s.profile, left, values, written))
    }

    /// The values of a list: those written, or a table's first column, as a
    /// value of the type `to` where there is one.
    fn set(&mut self, of: &Set, to: Option<Type>, row: &mut Row<'_>) -> Vec<(Term, Type)> {
        match of {
            Set::Table(table) => {
                if let Some(value) = self.value_of(table, row) {
                    return vec![value];
                }
                let at = table.at;
                let table = self.tabular(table);
                vec![self.column_as_list(table, to, at)]
            }
            Set::Listed(values) => {
                let mut listed = Vec::with_capacity(values.len());
                let mut i = 0;
                while i < values.len() {
                    listed.push(self.listed(&values[i], to, row));
                    i += 1;
                }
                listed
            }
        }
    }

    /// A value of a list, or a table that a name in it stands for.
    fn listed(&mut self, one: &Expr, to: Option<Type>, row: &mut Row<'_>) -> (Term, Type) {
        match &one.says {
            Says::Name(name)
                if row.find(&name.text).is_none() && self.is_table(&name.text, &name.stands) =>
            {
                let table = self.table_named(&name.text, name.at, &name.stands);
                self.column_as_list(table, to, name.at)
            }
            _ => self.term(one, row),
        }
    }
}

#[verus_verify]
impl Kql<'_> {
    /// What the grammar reads as a table, as the value it is: a name of a `let`
    /// that is no table, or a call that gives none.
    // unproved(pending #5243): a name or a call that the grammar reads as a table
    #[verus_verify(external_body)]
    pub(super) fn value_of(&mut self, of: &Tabular, row: &mut Row<'_>) -> Option<(Term, Type)> {
        if !of.stages.is_empty() {
            return None;
        }
        match &of.source.is {
            Primary::Named(name) => {
                if row.find(&name.text).is_none()
                    && (matches!(name.stands, Stands::Nothing)
                        || self.is_table(&name.text, &name.stands))
                {
                    return None;
                }
                Some(self.name(name, row).into_term())
            }
            Primary::Call(of) if !self.may_be_table(of) => Some(self.term(of, row)),
            Primary::Value(of) => {
                if self.table_of(of).is_some() {
                    return None;
                }
                Some(self.term(of, row))
            }
            Primary::Of(of) => self.value_of(of, row),
            _ => None,
        }
    }

    /// `toscalar(…)`.
    #[verus_spec(r =>
        requires
            of.says is Scalar,
        ensures
            walks(*old(self), *row, *final(self), *row, *of, r),
            of.says matches Says::Scalar(body) && is_rows(Seq::empty(), *body) ==> is_part(r),
        decreases *of, 0nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proof names the row around it")
    )]
    fn toscalar(&mut self, of: &Expr, row: &Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; }
        let Says::Scalar(body) = &of.says else {
            return self.lost(of.at, "toscalar");
        };
        // It is read once, before any row: no column of this one is in reach.
        let mut none = Row::nothing();
        proof! { assert(known(none.columns@) =~= Seq::empty()); }
        #[expect(
            clippy::collapsible_if,
            reason = "Verus has no `let` in a longer condition"
        )]
        if !holds_rows(body, &none) {
            if let Some((term, ty)) = self.value_of(body, &mut none) {
                proof! {
                    lemma_toscalar_stageless(k, *row, *self, *row, *of, Expressed::Value(term, ty));
                }
                return Expressed::Value(term, ty);
            }
        }
        let Some(table) = self.table_read(body, of.at) else {
            proof_decl! { let ghost mid = *self; }
            let r = self.lost(of.at, "toscalar");
            proof! {
                if !is_rows(Seq::empty(), **body) {
                    lemma_toscalar_stageless(k, *row, *self, *row, *of, r);
                } else {
                    lemma_toscalar_unread(k, mid, *self, *row, *of, r);
                }
            }
            return r;
        };
        proof_decl! { let ghost (mid, read) = (*self, table); }
        match self.scalar(table, of.at) {
            Some(value) => {
                proof! {
                    if !is_rows(Seq::empty(), **body) {
                        lemma_toscalar_stageless(k, *row, *self, *row, *of, value);
                    } else {
                        lemma_toscalar(k, mid, *self, *row, *of, read, value);
                    }
                }
                value
            }
            None => {
                proof_decl! { let ghost named = *self; }
                let r = self.lost(of.at, "toscalar");
                proof! {
                    if !is_rows(Seq::empty(), **body) {
                        lemma_toscalar_stageless(k, *row, *self, *row, *of, r);
                    } else {
                        lemma_goes_then(mid, named, *self);
                        lemma_toscalar_unnamed(k, mid, *self, *row, *of, read, r);
                    }
                }
                r
            }
        }
    }

    /// The table of a pipeline that an expression reads. Where a module has no room for it the
    /// query is one box: then it is none, and the walk has what it had.
    #[verus_spec(r =>
        ensures
            r is None ==> goes_on(*old(self), *final(self)) && final(self).s.large().len()
                > old(self).s.large().len(),
            r matches Some(t) ==> walks_body(*old(self), *final(self), t, *of),
        decreases *of, 6nat,
    )]
    fn table_read(&mut self, of: &Tabular, at: ByteSpan) -> Option<Table> {
        proof_decl! { let ghost before = *self; }
        if !self.s.apart() {
            self.s.too_large(at);
            proof! { lemma_read_back(before, *self); }
            return None;
        }
        let kept = self.s.kept();
        let (names, told, catalog, ordered, work) = (
            Rc::clone(&self.names),
            Rc::clone(&self.told),
            Rc::clone(&self.catalog),
            self.ordered,
            self.work,
        );
        let mut given = given_again(&self.given);
        std::mem::swap(&mut given, &mut self.given);
        let large = self.s.take_large();
        proof_decl! { let ghost clean = *self; }
        let table = self.tabular(of);
        proof_decl! { let ghost done = *self; }
        let fits = self.s.marks() == 0 && !self.is_too_much();
        self.s.again_large(large);
        // What stands for the numbers stays, and the tables that an `as` in the body named come
        // after it: the rest of the query may read them.
        if fits && self.given.len() > given.len() {
            let mut stood = self.given.split_off(given.len());
            given.append(&mut stood);
        }
        self.given = given;
        if self.names.len() > names.len() {
            // A `let` made in the body may have columns of names that came with it, which the
            // rest of the query does not write: it is made again where that reads it.
            self.made = Vec::new();
        }
        self.names = names;
        self.told = told;
        self.catalog = catalog;
        self.ordered = ordered;
        if fits {
            proof! { lemma_table_walked(before, clean, done, *self, table, *of); }
            return Some(table);
        }
        self.s.put_back(kept);
        self.made = Vec::new();
        if self.work < work {
            self.work = work;
        }
        self.s.too_large(at);
        proof! { lemma_read_back(before, *self); }
        None
    }

    /// Names a plan that a value is read from, which is evaluated once. None where the reader
    /// of a module does not read it or one named before it, or where no name is left: the query
    /// is one box then.
    #[verus_spec(r =>
        ensures
            goes_on(*old(self), *final(self)),
            r is None ==> final(self).s.large().len() > old(self).s.large().len(),
            r matches Some(p) ==> names_it(*old(self), *final(self), plan.formal(), p.formal()),
    )]
    fn read_once(&mut self, word: &str, plan: Plan, at: ByteSpan) -> Option<Plan> {
        proof_decl! { let ghost before = *self; }
        let name = convert::numbered(word, self.number());
        let name = self.free_name(name, at);
        if self.is_taken(&name) || !self.s.reads(&plan) {
            self.s.too_large(at);
            proof! { lemma_read_back(before, *self); }
            return None;
        }
        proof_decl! { let ghost of = plan.formal(); }
        let r = self.s.plan(&name, plan, true);
        proof! { lemma_read_once(before, *self, name@, of, r.formal()); }
        Some(r)
    }

    /// `a in (T)` and `a !in (T)`: whether it is one of the values of the table's first column.
    #[verus_spec(r =>
        requires
            in_rows(*of, known(old(row).columns@)),
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *of, 0nat,
    )]
    #[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
    fn in_table(&mut self, of: &Expr, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost (k, row0) = (*self, *row); }
        let Says::Among(written, lhs, Set::Table(body)) = &of.says else {
            return self.lost(of.at, "in");
        };
        let written = written.as_str();
        let left = self.term(lhs, row);
        proof_decl! { let ghost (k1, l) = (*self, left); }
        let at = body.at;
        let Some(table) = self.table_read(body, at) else {
            proof_decl! { let ghost mid = *self; }
            let r = self.lost(of.at, written);
            proof! {
                lemma_goes_then(k1, mid, *self);
                lemma_in_rows_unread(k, k1, *self, row0, *row, *of, l, r);
            }
            return r;
        };
        proof_decl! { let ghost (mid, read) = (*self, table); }
        let texts = !table.columns.is_empty() && matches!(table.columns[0].1, Type::Str);
        if !texts || !matches!(left.1, Type::Str) {
            let r = self.in_column(left, table, written, at);
            proof! { lemma_in_rows_unnamed(k, k1, mid, *self, row0, *row, *of, l, read, r); }
            return r;
        }
        let Some(list) = self.texts_of(table, at) else {
            proof_decl! { let ghost named = *self; }
            let r = self.lost(of.at, written);
            proof! {
                lemma_goes_then(mid, named, *self);
                lemma_in_rows_unnamed(k, k1, mid, *self, row0, *row, *of, l, read, r);
            }
            return r;
        };
        proof_decl! { let ghost x = list; }
        let mut values = Vec::new();
        values.push((list, Type::Dyn));
        let r = compared::among(self.s.followed(), left, values, written);
        proof! { lemma_in_rows(k, k1, mid, *self, row0, *row, *of, l, read, x, r); }
        Expressed::Test(r)
    }

    /// The same of a column that is no `string`, or of another value.
    #[verus_spec(r =>
        ensures
            is_part(r),
            goes_on(*old(self), *final(self)),
    )]
    #[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
    fn in_column(
        &mut self,
        left: (Term, Type),
        table: Table,
        written: &str,
        at: ByteSpan,
    ) -> Expressed {
        let to = looked_for(written, left.1);
        let mut values = Vec::new();
        values.push(self.column_as_list(table, to, at));
        Expressed::Test(listed_any(self.s.followed(), left, values, written))
    }

    /// The texts of a table's first column, as one list: each once.
    #[verus_spec(r =>
        requires
            table.columns@.len() > 0,
            table.columns@[0].1 == Type::Str,
        ensures
            goes_on(*old(self), *final(self)),
            r is None ==> final(self).s.large().len() > old(self).s.large().len(),
            r matches Some(x) ==> reads_texts(*old(self), *final(self), table, x),
    )]
    fn texts_of(&mut self, table: Table, at: ByteSpan) -> Option<Term> {
        proof_decl! { let ghost (before, was) = (*self, table); }
        let name = table.columns[0].0.clone();
        let mut aggs = Vec::new();
        let field = Term::field(&name, None);
        proof_decl! { let ghost of = field; }
        aggs.push(Aggregate::new(&name, Agg::Set(field)));
        proof_decl! { let ghost listed_aggs = aggs@; }
        let plan = table.plan.group(Keys::None, aggs, OnEmpty::Row);
        proof_decl! { let ghost grouped = plan.formal(); }
        let plan = self.read_once("set", plan, at)?;
        proof_decl! { let ghost by_name = plan.formal(); }
        let x = Term::scalar(plan, &name);
        proof! {
            let input = was.plan.formal();
            let agg = crate::made::nodes::aggregate_json(was.columns@[0].0@, Agg::Set(of));
            let none = Seq::<(String, Term)>::empty();
            assert(crate::made::each_pair(none)->List_0 =~= Seq::<opentide_semantics::json::Json>::empty());
            assert(crate::made::each(listed_aggs)->List_0 =~= seq![agg]);
            assert(seq![("input"@, input), ("keys"@, crate::made::each_pair(none))]
                + Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty()
                + seq![("aggs"@, crate::made::each(listed_aggs))]
                + seq![("on_empty"@, OnEmpty::Row.formal())]
                =~= super::texts_held::set_of(input, agg));
            lemma_reads_texts(before, *self, was, grouped, by_name, of, x);
        }
        Some(x)
    }

    /// The first column of a table's one row.
    /// `None` when nobody knows which that is.
    #[verus_spec(r =>
        ensures
            goes_on(*old(self), *final(self)),
            r is None && table.columns@.len() > 0 ==> final(self).s.large().len() > old(
                self,
            ).s.large().len(),
            r matches Some(v) ==> table.columns@.len() > 0 && is_part(v) && (table.order@.len() == 0
                ==> reads_first(*old(self), *final(self), table, v)),
    )]
    pub(super) fn scalar(&mut self, table: Table, at: ByteSpan) -> Option<Expressed> {
        if table.columns.is_empty() {
            return None;
        }
        proof_decl! { let ghost (before, was) = (*self, table); }
        let name = table.columns[0].0.clone();
        let ty = table.columns[0].1;
        // Of several rows an engine takes any: the first in their order is said.
        // unproved(pending #5243): a table in an order, which no covered body has
        let table = if table.order.is_empty() {
            table
        } else {
            first_of(table, 1)
        };
        let plan = self.read_once("scalar", table.plan, at)?;
        proof_decl! { let ghost by_name = plan.formal(); }
        let term = Term::scalar(plan, &name);
        proof_decl! { let ghost alone = term; }
        // No row gives no value, and a string has one.
        let term = if matches!(ty, Type::Str) {
            or_empty(term)
        } else {
            term
        };
        proof! {
            if was.order@.len() == 0 {
                lemma_reads_first(before, *self, was, by_name, alone, term, ty);
            }
        }
        Some(Expressed::Value(term, ty))
    }
}

impl Kql<'_> {
    /// The name of a table where a value stands: its first column.
    fn table_value(&mut self, of: &Name) -> Expressed {
        let table = self.table_named(&of.text, of.at, &of.stands);
        match self.scalar(table, of.at) {
            Some(value) => value,
            None => self.undefined(&of.text, of.at),
        }
    }
}

#[verus_verify]
impl Kql<'_> {
    /// Every value of a table's first column, as one list.
    #[verus_spec(r =>
        ensures
            goes_on(*old(self), *final(self)),
    )]
    #[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
    fn column_as_list(&mut self, table: Table, to: Option<Type>, at: ByteSpan) -> (Term, Type) {
        if table.columns.is_empty() {
            // No plan reads the table, so the box says what is in it.
            let text = self.whole_text(at);
            let of = Term::boxed(Boxed::new("in", Why::Unsupported, text));
            return (of.at(self.s.place(at), self.s.via()), Type::Dyn);
        }
        let name = table.columns[0].0.clone();
        let (of, ty) = convert::column(self.s.followed(), &name, table.columns[0].1, to);
        let mut aggs = Vec::new();
        aggs.push(convert::set_of(&name, of, ty));
        let plan = table.plan.group(Keys::None, aggs, OnEmpty::Row);
        let Some(plan) = self.read_once("set", plan, at) else {
            let of = Term::boxed(Boxed::new("in", Why::Unsupported, self.whole_text(at)));
            return (of.at(self.s.place(at), self.s.via()), Type::Dyn);
        };
        (Term::scalar(plan, &name), Type::Dyn)
    }
}

#[verus_verify]
impl Row<'_> {
    /// Whether an expression is the name of a `dynamic` column.
    #[verus_spec(r =>
        ensures
            r ==> of.says is Name,
    )]
    pub(super) fn find_dyn(&self, of: &Expr) -> bool {
        matches!(&of.says, Says::Name(name) if matches!(self.find(&name.text), Some(Type::Dyn)))
    }
}

/// Whether a function asks for the lists of the argument with this number, so that a column
/// there is read as the row has it: one that it reads as a list, or puts in a list or a bag.
// unproved(no-decision): which of two walks is taken, and each has the same contract
#[verus_verify(external_body)]
pub(super) fn reads_stored(name: &str, i: usize) -> bool {
    matches!(
        name,
        "array_concat"
            | "set_union"
            | "strcat"
            | "strcat_delim"
            | "tostring"
            | "bag_pack"
            | "pack"
            | "pack_dictionary"
            | "pack_array"
            | "coalesce"
    ) || (i == 0
        && matches!(
            name,
            "array_length"
                | "arraylength"
                | "array_index_of"
                | "set_has_element"
                | "array_slice"
                | "strcat_array"
                | "bag_keys"
        ))
}

/// Whether a function only looks at the argument with this number, or writes it as a text: it
/// gives on none of its elements, so it asks for the column's own list alone.
// unproved(no-decision): what is asked of the copies, and each answer has the same contract
#[verus_verify(external_body)]
pub(super) fn looks(name: &str, i: usize) -> bool {
    writes_text(name)
        || (i == 0
            && matches!(
                name,
                "array_length"
                    | "arraylength"
                    | "array_index_of"
                    | "set_has_element"
                    | "strcat_array"
                    | "bag_keys"
            ))
}

/// Whether a function writes each of its arguments as a text.
// unproved(no-decision): what is asked of the copies, and each answer has the same contract
#[verus_verify(external_body)]
pub(super) fn writes_text(name: &str) -> bool {
    matches!(name, "tostring" | "strcat" | "strcat_delim")
}

/// The type of a column that no table is known to have, by its name.
// unproved(no-promise): nothing is asked of the type of such a column
#[verus_verify(external_body)]
fn undeclared(name: &str) -> Type {
    custom(name)
}

/// Whether a column of a type is read as the row has it: a loose one whose lists are known.
#[verus_spec(r =>
    ensures
        r ==> loose(ty),
)]
fn holds_lists(row: &Row<'_>, name: &str, ty: Type, within: bool) -> bool {
    ty.is_loose() && lists_known(row, name, within)
}

/// Whether the column of a name has its lists as they came: `within` its elements too.
// unproved(pending #5243): `Copies` claims nothing of which columns have their lists; the meaning
// allows both readings of a column, so the cases hold this choice
#[verus_verify(external_body)]
fn lists_known(row: &Row<'_>, name: &str, within: bool) -> bool {
    row.copies.is_some_and(|of| {
        if within {
            of.has_lists_within(name)
        } else {
            of.has_list(name)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{looks, reads_stored};

    /// A function that only looks at a list asks nothing of the lists within it; one that
    /// passes its elements on does.
    #[test]
    fn what_looks_at_a_list_asks_for_its_own_alone() {
        for name in [
            "array_length",
            "bag_keys",
            "strcat_array",
            "set_has_element",
        ] {
            assert!(reads_stored(name, 0) && looks(name, 0) && !looks(name, 1));
        }
        for name in ["array_concat", "set_union", "bag_pack", "pack_array"] {
            assert!(reads_stored(name, 0) && !looks(name, 0));
        }
        for name in ["tostring", "strcat"] {
            assert!(reads_stored(name, 1) && looks(name, 1));
        }
    }
}
