//! A function or a field as a condition.

#[cfg(verus_keep_ghost)]
use super::chain;
#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is};
#[cfg(verus_keep_ghost)]
use super::nulls::{constant_answer, lacking, one_names, some_lack};
#[cfg(verus_keep_ghost)]
use super::script::{
    all_optional, each_worth, lemma_all_worked_step, lemma_fields_add, lemma_no_reads,
    lemma_plain_with, lemma_two_values, lemma_values_ran, some_sure, terms_of, values_read, views, went_on,
    with_field,
};
#[cfg(verus_keep_ghost)]
use super::shape::{any_mapped, lemma_names, lemma_some_names};
use super::{Cond, Lower, is_field, reads_a_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    anywhere, bare, call, constant, is_predicate, later_named, mapped_in, none_mapped,
    odd_network as odd_in, runs_and_holds, runs_with_values, script_call as in_script,
    script_runs, script_says, text_of_call, texts_after, texts_follow,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, all_worked, are_picks, boxed_name, compared_in_script, index_holds as index_says,
    is_field as field_in, literal_in, names_a_field, reads, some_argument_stops, some_names, stops,
    test_says, type_in, wildcard_shape, worked,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked, asked, is_mapped, read_as, value_of};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
use crate::glob::{Mark, like};
#[cfg(verus_keep_ghost)]
use crate::glob::{Part, is_like, parts};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call};
use crate::index::{any_of, equal, in_networks, negated, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, beside, is_address, is_literal, is_one, itself, own_address};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, case_says, each, op_says, plainly, put_in, says, says_function,
    says_term, terms_say,
};
use crate::texts::address::{addressed, as_own};
#[cfg(verus_keep_ghost)]
use crate::told::{
    self, alike, gives, lemma_all_tells, lemma_compared, lemma_each, lemma_literal_tells,
    lemma_not_tells, lemma_present_tells, lemma_tests_tell, lemma_text_worth, one_meets, plain,
    tells, tests, there, true_when, worth,
};
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{function_form, lower_form};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::pred;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, on_texts, test as tested_by};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;
use opentide_eql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, ends, fold, glob, starts};
use vstd::prelude::*;

verus! {

/// Whether a character of a pattern of the index is read as more than itself.
pub(super) open spec fn is_mark(c: char) -> bool {
    c == '*' || c == '?' || c == '\\'
}

/// Whether a text has one.
pub(super) open spec fn marked(text: Text) -> bool {
    exists|i: int| 0 <= i < text.len() && is_mark(#[trigger] text[i])
}

/// The parts of a text in which each character is itself.
spec fn alone_each(text: Text) -> Seq<Part> {
    Seq::new(text.len(), |i: int| Part::Is(seq![text[i]]))
}

/// The pieces of a text in which each character is itself.
spec fn pieces_each(text: Text) -> Seq<Piece> {
    Seq::new(text.len(), |i: int| Piece::Is(seq![text[i]]))
}

/// The keys that stand in another's place.
pub(super) open spec fn renamed_in(of: Lower) -> Seq<(Text, Text)> {
    super::renamed(of.renamed)
}

/// Whether a field is optional.
pub(super) open spec fn field_optional(of: Expr) -> bool {
    of.says matches Says::Field { optional, .. } && optional
}

/// What a call of a field answers: nothing where the field is optional and no
/// index has it.
pub(super) open spec fn of_field(q: Asked, field: Expr, holds: bool) -> Option<bool> {
    match field.says {
        Says::Field { name, optional } => if optional && !is_mapped(q, name@) {
            None
        } else {
            Some(holds)
        },
        _ => Some(holds),
    }
}

/// The name of a field.
pub(super) open spec fn field_name(of: Expr) -> Text {
    match of.says {
        Says::Field { name, .. } => name@,
        _ => Seq::empty(),
    }
}

/// What a call answers where a box says it: nothing where every field it reads
/// is optional and no index has one.
pub(super) open spec fn boxed_answer(
    q: Asked,
    fields: Seq<(Text, bool)>,
    nothing: bool,
    holds: bool,
) -> Option<bool> {
    let optional = all_optional(Seq::empty(), fields);
    if nothing && !some_sure(fields) && optional.len() > 0 && !(exists|i: int|
        0 <= i < optional.len() && is_mapped(q, #[trigger] optional[i])) {
        None
    } else {
        Some(holds)
    }
}

/// A node with one part and no field of its own has what that part has.
proof fn lemma_only_part(q: Asked, of: Expr, part: Expr)
    requires
        parts_of(of) == seq![part],
        of.says is Signed || of.says is Call,
    ensures
        mapped_in(q, of) == mapped_in(q, part),
{
    assert(parts_of(of)[0] == part);
}

/// What a call's arguments read of mapped fields, the call does.
proof fn lemma_mapped_args(q: Asked, of: Expr, args: Seq<Expr>)
    requires
        of.says is Call,
        parts_of(of) == args,
    ensures
        mapped_in(q, of) == exists|i: int| 0 <= i < args.len() && mapped_in(q, #[trigger] args[i]),
{
}

/// Texts name no field.
proof fn lemma_texts_name_nothing(args: Seq<Expr>)
    requires
        texts_follow(args),
    ensures
        !later_named(args),
{
    assert forall|i: int| 1 <= i < args.len() implies !names_a_field(#[trigger] args[i]) by {
        assert(args[i].says is Text);
    }
}

/// What reads a field names one.
proof fn lemma_names_read(of: Expr)
    requires
        reads(of).len() > 0,
    ensures
        names_a_field(of),
{
    if !names_a_field(of) {
        lemma_no_reads(of);
    }
}

/// A script stops at an argument that stands alone where that stops.
proof fn lemma_only_argument_stops(q: Asked, args: Seq<Expr>, picks: Seq<Value>)
    requires
        args.len() == 1,
    ensures
        meaning::values::some_argument_stops(q, args, picks, false, 1) == meaning::values::stops(
            q,
            args[0],
            picks,
            false,
        ),
{
    let none = args.drop_last();
    assert(none =~= Seq::<Expr>::empty());
    let n = all_reads(none).len() as int;
    assert(n == 0);
    assert(picks.skip(n) =~= picks);
    assert(!meaning::values::some_argument_stops(q, none, picks.take(n), false, 1));
    assert(args.last() == args[0]);
}

/// A script stops at a field that has no value, also behind `+` or `string()`.
proof fn lemma_wrapped(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        bare(q, of).says matches Says::Field { name, .. } && !there(value_of(q, name@)),
    ensures
        meaning::values::stops(q, of, picks, false),
        literal_in(of) is None,
    decreases of,
{
    match of.says {
        Says::Signed { of: x, .. } => lemma_wrapped(q, *x, picks),
        Says::Call { args, .. } => {
            assert(is_smaller_than(args@[0], of)) by {
                lemma_parts_smaller(of);
                assert(parts_of(of)[0] == args@[0]);
            }
            reveal_strlit("string");
            reveal_strlit("substring");
            reveal_strlit("indexOf");
            assert("string"@.len() == 6 && "substring"@.len() == 9 && "indexOf"@.len() == 7);
            lemma_only_argument_stops(q, args@, picks);
            lemma_wrapped(q, args@[0], picks);
        },
        _ => {},
    }
}

/// `true` beside a field that is no date and no address is only values.
proof fn lemma_true_readings(ty: Ty)
    requires
        !(ty is Time || ty is Ip),
    ensures
        forall|i: int|
            0 <= i < beside(Written::Bool(true), ty).len() ==> (#[trigger] beside(
                Written::Bool(true),
                ty,
            )[i]) is Value || beside(Written::Bool(true), ty)[i] is Version,
{
    let of = Written::Bool(true);
    assert(crate::indexed::text_of(of) == "true"@);
    assert(crate::indexed::boolean_in("true"@) == Some(true));
    if ty is Unknown {
        let says = crate::indexed::Stands::Value(Value::Str("true"@));
        assert(crate::indexed::unknown_beside(of) =~= seq![
            crate::indexed::Stands::Value(Value::Bool(true)),
        ]);
        assert(beside(of, ty) =~= seq![says] + crate::indexed::unknown_beside(of));
    }
}

/// A field with no value is none of some values.
proof fn lemma_none_is(
    e: Env,
    own: Map<Text, Text>,
    v: Value,
    ty: Ty,
    literal: Value,
    of: Seq<crate::indexed::Stands>,
)
    requires
        !there(v),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Value || of[i] is Version,
    ensures
        !is_literal(e, own, v, ty, literal, of),
{
    lemma_none_listed(v);
    assert forall|i: int| 0 <= i < of.len() implies !is_one(
        e,
        own,
        v,
        ty,
        literal,
        #[trigger] of[i],
    ) by {}
}

/// Whether a call ignores case.
spec fn folded_in(node: Expr) -> bool {
    node.says matches Says::Call { folded, .. } && folded
}

/// Whether the index can be asked about a field and these texts.
spec fn indexable(name: Text, args: Seq<Expr>, first: Expr, texts: Seq<String>) -> bool {
    &&& first.says is Field
    &&& is_predicate(name)
    &&& args.len() >= 2
    &&& name != "cidrMatch"@ ==> texts.len() == 1
    &&& texts.len() >= 1
    &&& args[1].says matches Says::Text(t) && t@ == texts[0]@
}

/// Whether a way of asking a call gives what the meaning says of it, and has what
/// it needs.
spec fn asked_so(q: Asked, node: Expr, name: Text, args: Seq<Expr>, way: Way) -> bool {
    let folded = folded_in(node);
    match way {
        Way::Box(nothing) => call(q, node) == boxed_answer(
            q,
            all_reads(args),
            nothing,
            asked(q, boxed_name(name, folded), node.at),
        ),
        Way::Index(first, texts) => call(q, node) == of_field(
            q,
            *first,
            index_says(q, name, folded, value_of(q, field_name(*first)), views(texts@)),
        ),
        Way::Script(_) => call(q, node) == in_script(q, node),
    }
}

/// Another function, or another count of arguments, is a box.
proof fn lemma_refused(q: Asked, node: Expr, name: Text, folded: bool, args: Seq<Expr>)
    requires
        node.says matches Says::Call { name: n, folded: f, args: x } && n@ == name && f == folded
            && x@ == args,
        !is_predicate(name) || args.len() < 2 || name != "cidrMatch"@ && args.len() != 2,
    ensures
        call(q, node) == Some(asked(q, boxed_name(name, folded), node.at)),
{
    assert(text_of_call(name, folded) =~= boxed_name(name, folded));
}

/// What the meaning says of a predicate with no field first, or with one that it
/// does not allow.
proof fn lemma_other_call(q: Asked, node: Expr, name: Text, folded: bool, args: Seq<Expr>)
    requires
        node.says matches Says::Call { name: n, folded: f, args: x } && n@ == name && f == folded
            && x@ == args,
        is_predicate(name),
        args.len() >= 2,
        name != "cidrMatch"@ ==> args.len() == 2,
    ensures
        ({
            let is = Some(asked(q, boxed_name(name, folded), node.at));
            let odd = name == "cidrMatch"@ && odd_in(args);
            &&& !meaning::conditions::allowed(q, name, args) ==> call(q, node) == is
            &&& meaning::conditions::allowed(q, name, args) ==> {
                &&& bare(q, args[0]).says is Unnamed ==> call(q, node) == is
                &&& !(bare(q, args[0]).says is Unnamed || bare(q, args[0]).says is Field) ==> call(
                    q,
                    node,
                ) == if odd {
                    is
                } else {
                    in_script(q, node)
                }
            }
        }),
{
    assert(text_of_call(name, folded) =~= boxed_name(name, folded));
}

/// What the meaning says of a predicate whose first argument is a field.
proof fn lemma_field_call(
    q: Asked,
    node: Expr,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    first: Expr,
)
    requires
        node.says matches Says::Call { name: n, folded: f, args: x } && n@ == name && f == folded
            && x@ == args,
        is_predicate(name),
        meaning::conditions::allowed(q, name, args),
        first.says is Field,
        bare(q, args[0]) == first,
        reads(args[0]) == reads(first),
        mapped_in(q, args[0]) == mapped_in(q, first),
    ensures
        ({
            let odd = name == "cidrMatch"@ && odd_in(args);
            let is = asked(q, boxed_name(name, folded), node.at);
            &&& odd && texts_follow(args) || !texts_follow(args) && !later_named(args) ==> call(
                q,
                node,
            ) == boxed_answer(q, all_reads(args), true, is)
            &&& !odd && texts_follow(args) ==> call(q, node) == of_field(
                q,
                first,
                index_says(q, name, folded, value_of(q, field_name(first)), texts_after(args)),
            )
            &&& !odd && !texts_follow(args) && later_named(args) ==> call(q, node) == in_script(
                q,
                node,
            )
        }),
{
    let (field, optional) = match first.says {
        Says::Field { name, optional } => (name@, optional),
        _ => arbitrary(),
    };
    assert(reads(first) =~= seq![(field, optional)]);
    assert(text_of_call(name, folded) =~= boxed_name(name, folded));
    lemma_parts_smaller(node);
    assert(parts_of(node) =~= args);
    lemma_mapped_args(q, node, args);
    assert(mapped_in(q, first) == (!optional || is_mapped(q, field))) by {
        lemma_field_mapped(q, first);
    }
    if texts_follow(args) {
        lemma_texts_name_nothing(args);
    }
    if !later_named(args) {
        lemma_first_reads(args);
        assert(all_reads(args) =~= seq![(field, optional)]);
        lemma_one_field(field, optional);
        let kept = all_optional(Seq::empty(), seq![(field, optional)]);
        if optional {
            assert(kept =~= seq![field]);
            assert(kept[0] == field);
        }
        if optional && !is_mapped(q, field) {
            assert forall|i: int| 0 <= i < args.len() implies !mapped_in(q, #[trigger] args[i]) by {
                if i > 0 {
                    lemma_unnamed_unmapped(q, args[i]);
                }
            }
        }
    } else if optional && !is_mapped(q, field) && !mapped_in(q, node) {
        assert(names_a_field(args[0])) by {
            lemma_names_read(args[0]);
        }
        lemma_wrapped(q, args[0], Seq::new(reads(args[0]).len(), |i: int| Value::Missing));
        let given = meaning::conditions::constant_args(q, args);
        assert(given[0] == meaning::conditions::constant(q, args[0]));
        assert(given[0] is Missing);
        assert(in_script(q, node) is None);
    }
}

/// The meaning of a field as a condition.
proof fn lemma_field_meaning(q: Asked, whole: Expr, node: Expr)
    requires
        node.says is Field,
    ensures
        ({
            let ty = type_in(q, node);
            meaning::conditions::answer(q, whole, node) == of_field(
                q,
                node,
                is_literal(
                    q.env,
                    q.own,
                    value_of(q, field_name(node)),
                    ty,
                    Value::Bool(true),
                    beside(Written::Bool(true), ty),
                ),
            )
        }),
{
    let ty = type_in(q, node);
    let name = field_name(node);
    let written = Written::Bool(true);
    assert(meaning::conditions::indexed_as(meaning::conditions::field_kind(q, name, ty), written)
        == written);
    assert(meaning::conditions::readings(q, name, ty, written) == beside(written, ty));
    assert(itself(written) == Value::Bool(true));
    if ty is Double {
        lemma_true_readings(ty);
        assert(beside(written, ty) =~= seq![crate::indexed::Stands::Value(Value::Bool(true))]);
        assert(beside(written, ty)[0] != crate::indexed::Stands::Value(
            meaning::conditions::minus_zero(),
        ));
    }
}

/// A condition over a field answers [`of_field`]: `has` says that an index has
/// the field where it is optional, and what holds is false where it is safe and
/// there is no answer.
proof fn lemma_of_field(q: Asked, w: World, at: Scope, r: Cond, field: Expr, holds: bool)
    requires
        field.says is Field,
        true_when(w, r.holds, at, holds),
        r.has is Some <==> field_optional(field),
        r.has matches Some(has) ==> true_when(w, has, at, is_mapped(q, field_name(field))),
        r.safe && field_optional(field) && !is_mapped(q, field_name(field)) ==> !holds,
    ensures
        answers(w, r, at, of_field(q, field, holds)),
{
}

/// The one optional field a part read is mapped where `has` says one is.
proof fn lemma_one_mapped(q: Asked, names: Seq<String>, name: Text)
    requires
        views(names) == seq![name],
    ensures
        any_mapped(q, names) == is_mapped(q, name),
{
    assert(views(names).len() == names.len());
    assert(views(names)[0] == names[0]@);
    if any_mapped(q, names) {
        let i = choose|i: int| 0 <= i < names.len() && is_mapped(q, #[trigger] names[i]@);
        assert(i == 0);
    }
}

/// A field is mapped where it is not optional, or an index has it.
proof fn lemma_field_mapped(q: Asked, of: Expr)
    requires
        of.says is Field,
    ensures
        mapped_in(q, of) == (of.says matches Says::Field { name, optional } && (!optional
            || is_mapped(q, name@))),
{
    lemma_parts_smaller(of);
    assert(parts_of(of) =~= Seq::empty());
}

/// A text with no mark is each of its characters.
proof fn lemma_plain_shape(text: Text, rest: Text)
    requires
        !marked(text),
    ensures
        wildcard_shape(text + rest) == alone_each(text) + wildcard_shape(rest),
    decreases text.len(),
{
    let all = text + rest;
    if text.len() == 0 {
        assert(all =~= rest);
        assert(alone_each(text) + wildcard_shape(rest) =~= wildcard_shape(rest));
    } else {
        let more = text.skip(1);
        assert(!is_mark(text[0]));
        assert forall|i: int| 0 <= i < more.len() implies !is_mark(#[trigger] more[i]) by {
            assert(more[i] == text[i + 1]);
        }
        lemma_plain_shape(more, rest);
        assert(all.skip(1) =~= more + rest);
        assert(all[0] == text[0]);
        assert(alone_each(text) + wildcard_shape(rest) =~= seq![Part::Is(seq![text[0]])] + (
        alone_each(more) + wildcard_shape(rest)));
    }
}

/// The pieces of such parts, in a case that keeps the number of characters.
proof fn lemma_alone_pieces(text: Text, after: Seq<Part>, case: Case, folded: Text)
    requires
        folded.len() == text.len(),
        forall|i: int|
            0 <= i < text.len() ==> fold(case, seq![#[trigger] text[i]]) == seq![folded[i]],
    ensures
        crate::glob::shape(alone_each(text) + after, case) == pieces_each(folded)
            + crate::glob::shape(after, case),
    decreases text.len(),
{
    let all = alone_each(text) + after;
    if text.len() == 0 {
        assert(all =~= after);
        assert(pieces_each(folded) + crate::glob::shape(after, case) =~= crate::glob::shape(
            after,
            case,
        ));
    } else {
        let (more, less) = (text.skip(1), folded.skip(1));
        assert forall|i: int| 0 <= i < more.len() implies fold(case, seq![#[trigger] more[i]])
            == seq![less[i]] by {
            assert(more[i] == text[i + 1]);
        }
        lemma_alone_pieces(more, after, case, less);
        assert(all.skip(1) =~= alone_each(more) + after);
        let one = seq![text[0]];
        assert(all[0] == Part::Is(one));
        reveal_with_fuel(crate::glob::letters, 3);
        assert(one.skip(1) =~= Seq::<char>::empty());
        assert(one =~= seq![one[0]]);
        assert(fold(case, one) == seq![folded[0]]);
        assert(crate::glob::letters(one, case) =~= seq![Piece::Is(seq![folded[0]])]);
        assert(pieces_each(folded) + crate::glob::shape(after, case) =~= seq![
            Piece::Is(seq![folded[0]]),
        ] + (pieces_each(less) + crate::glob::shape(after, case)));
    }
}

/// Characters, each as itself, take the start of a text.
proof fn lemma_each_first(s: Text, w: Text, rest: Seq<Piece>)
    ensures
        glob(s, pieces_each(w) + rest) == (starts(s, w) && glob(s.skip(w.len() as int), rest)),
    decreases w.len(),
{
    let all = pieces_each(w) + rest;
    if w.len() == 0 {
        assert(all =~= rest);
        assert(s.skip(0) =~= s);
        assert(s.take(0) =~= w);
    } else {
        let more = w.skip(1);
        assert(all[0] == Piece::Is(seq![w[0]]));
        assert(all.skip(1) =~= pieces_each(more) + rest);
        if s.len() > 0 {
            let less = s.skip(1);
            lemma_each_first(less, more, rest);
            assert(s.take(1) =~= seq![s[0]]);
            if starts(s, seq![w[0]]) && starts(less, more) {
                assert(s.take(w.len() as int) =~= s.take(1) + less.take(more.len() as int));
                assert(w =~= seq![w[0]] + more);
                assert(less.skip(more.len() as int) =~= s.skip(w.len() as int));
            }
            if starts(s, w) {
                assert(seq![s[0]] =~= seq![w[0]]) by {
                    assert(s.take(w.len() as int)[0] == s[0]);
                }
                assert(less.take(more.len() as int) =~= more) by {
                    assert forall|i: int| 0 <= i < more.len() implies less[i] == more[i] by {
                        assert(s.take(w.len() as int)[i + 1] == w[i + 1]);
                    }
                }
                assert(less.skip(more.len() as int) =~= s.skip(w.len() as int));
            }
        }
    }
}

/// Any run and then characters: the text ends with them.
proof fn lemma_each_last(s: Text, w: Text)
    ensures
        glob(s, seq![Piece::Run] + pieces_each(w)) == ends(s, w),
{
    let lits = pieces_each(w);
    let none = Seq::<Piece>::empty();
    crate::sigma::like::lemma_run_first(s, lits);
    assert(lits + none =~= lits);
    assert forall|at: int| 0 <= at <= s.len() implies glob(#[trigger] s.skip(at), lits) == (at
        == s.len() - w.len() && ends(s, w)) by {
        lemma_each_first(s.skip(at), w, none);
        let left = s.skip(at);
        if glob(left, lits) {
            assert(left.skip(w.len() as int).len() == 0);
            assert(left.take(w.len() as int) =~= left);
        }
        if at == s.len() - w.len() && ends(s, w) {
            assert(left.take(w.len() as int) =~= left);
            assert(left.skip(w.len() as int) =~= Seq::empty());
        }
    }
    if ends(s, w) {
        assert(glob(s.skip(s.len() - w.len()), lits));
    }
}

/// And any run again behind them: the text contains them.
proof fn lemma_each_within(s: Text, w: Text)
    ensures
        glob(s, seq![Piece::Run] + (pieces_each(w) + seq![Piece::Run]))
            == opentide_semantics::text::contains(s, w),
{
    let run = seq![Piece::Run];
    let all = pieces_each(w) + run;
    crate::sigma::like::lemma_run_first(s, all);
    assert forall|at: int| 0 <= at <= s.len() implies glob(#[trigger] s.skip(at), all) == starts(
        s.skip(at),
        w,
    ) by {
        lemma_each_first(s.skip(at), w, run);
        let after = s.skip(at).skip(w.len() as int);
        lemma_run_takes(after);
    }
}

/// Any run at the end takes what is left.
proof fn lemma_run_takes(s: Text)
    ensures
        glob(s, seq![Piece::Run]),
    decreases s.len(),
{
    let run = seq![Piece::Run];
    let none = Seq::<Piece>::empty();
    assert(run.skip(1) =~= none);
    assert(run[0] == Piece::Run);
    reveal_with_fuel(glob, 2);
    assert(glob(s, none) == (s.len() == 0));
    if s.len() > 0 {
        lemma_run_takes(s.skip(1));
    }
}

/// What the index's pattern of a text with no mark asks for, part by part.
spec fn asked_pieces(text: Text, case: Case, within: bool) -> Seq<Piece> {
    let behind: Seq<Piece> = if within {
        seq![Piece::Run]
    } else {
        Seq::empty()
    };
    seq![Piece::Run] + (pieces_each(fold(case, text)) + behind)
}

/// The pattern that the module would write for it.
spec fn pattern_around(text: Text, within: bool) -> Text {
    if within {
        "*"@ + text + "*"@
    } else {
        "*"@ + text
    }
}

/// The pattern is the text's characters after any run, and before one.
proof fn lemma_plain_asks(text: Text, case: Case, within: bool)
    requires
        !marked(text),
        case is Exact || case is Ascii,
    ensures
        crate::glob::shape(wildcard_shape(pattern_around(text, within)), case) == asked_pieces(
            text,
            case,
            within,
        ),
{
    reveal_strlit("*");
    let star = "*"@;
    let folded = fold(case, text);
    assert forall|i: int| 0 <= i < text.len() implies fold(case, seq![#[trigger] text[i]]) == seq![
        folded[i],
    ] by {
        assert(fold(case, seq![text[i]]) =~= seq![folded[i]]);
    }
    assert(wildcard_shape(star.skip(1)) =~= Seq::<Part>::empty()) by {
        assert(star.skip(1) =~= Seq::<char>::empty());
    }
    let tail: Seq<Part> = if within {
        seq![Part::Run]
    } else {
        Seq::empty()
    };
    let rest: Text = if within {
        star
    } else {
        Seq::empty()
    };
    assert(wildcard_shape(rest) =~= tail);
    lemma_plain_shape(text, rest);
    let all = star + (text + rest);
    assert(all[0] == '*');
    assert(all.skip(1) =~= text + rest);
    let shape = seq![Part::Run] + (alone_each(text) + tail);
    assert(wildcard_shape(all) == shape);
    assert(all =~= pattern_around(text, within));
    assert(shape.skip(1) =~= alone_each(text) + tail);
    lemma_alone_pieces(text, tail, case, folded);
    let behind: Seq<Piece> = if within {
        seq![Piece::Run]
    } else {
        Seq::empty()
    };
    assert(crate::glob::shape(tail, case) =~= behind) by {
        reveal_with_fuel(crate::glob::shape, 2);
    }
    assert(crate::glob::shape(shape, case) =~= asked_pieces(text, case, within));
}

/// The index's pattern of a text with no mark asks what the operator asks.
proof fn lemma_plain_pattern(
    e: Env,
    own: Map<Text, Text>,
    v: Value,
    text: Text,
    case: Case,
    within: bool,
)
    requires
        !marked(text),
        case is Exact || case is Ascii,
    ensures
        is_like(v, wildcard_shape(pattern_around(text, within)), case) == one_meets(
            e,
            own,
            if within {
                means::Op::Contains
            } else {
                means::Op::Suffix
            },
            case,
            v,
            seq![Value::Str(text)],
        ),
{
    lemma_plain_asks(text, case, within);
    let asks = asked_pieces(text, case, within);
    let op = if within {
        means::Op::Contains
    } else {
        means::Op::Suffix
    };
    let values = seq![Value::Str(text)];
    let all_of = listed(one(v));
    assert forall|i: int| 0 <= i < all_of.len() implies (compare(
        e,
        own,
        plain(op, case),
        #[trigger] all_of[i],
        values[0],
    ) is True) == (one(all_of[i]) matches Value::Str(s) && glob(fold(case, s), asks)) by {
        lemma_compare_asks(e, own, all_of[i], text, case, within);
    }
    let wild = wildcard_shape(pattern_around(text, within));
    if is_like(v, wild, case) {
        let i = choose|i: int|
            0 <= i < all_of.len() && (one(#[trigger] all_of[i]) matches Value::Str(s) && glob(
                fold(case, s),
                crate::glob::shape(wild, case),
            ));
        assert(compare(e, own, plain(op, case), all_of[i], values[0]) is True);
    }
}

/// The same of one value.
proof fn lemma_compare_asks(
    e: Env,
    own: Map<Text, Text>,
    v: Value,
    text: Text,
    case: Case,
    within: bool,
)
    ensures
        (compare(
            e,
            own,
            plain(
                if within {
                    means::Op::Contains
                } else {
                    means::Op::Suffix
                },
                case,
            ),
            v,
            Value::Str(text),
        ) is True) == (one(v) matches Value::Str(s) && glob(
            fold(case, s),
            asked_pieces(text, case, within),
        )),
{
    reveal(on_texts);
    let folded = fold(case, text);
    if let Value::Str(s) = one(v) {
        if within {
            lemma_each_within(fold(case, s), folded);
        } else {
            assert(pieces_each(folded) + Seq::<Piece>::empty() =~= pieces_each(folded));
            lemma_each_last(fold(case, s), folded);
        }
    }
}

/// What reads no field has no mapped one.
proof fn lemma_unnamed_unmapped(q: Asked, of: Expr)
    requires
        !names_a_field(of),
    ensures
        !mapped_in(q, of),
    decreases of,
{
    lemma_names(of);
    lemma_parts_smaller(of);
    assert forall|i: int| 0 <= i < parts_of(of).len() implies !mapped_in(
        q,
        #[trigger] parts_of(of)[i],
    ) by {
        lemma_unnamed_unmapped(q, parts_of(of)[i]);
    }
}

/// Arguments that read no field after the first add none to what it reads.
proof fn lemma_first_reads(args: Seq<Expr>)
    requires
        args.len() >= 1,
        !later_named(args),
    ensures
        all_reads(args) == reads(args[0]),
    decreases args.len(),
{
    let before = args.drop_last();
    reveal_with_fuel(all_reads, 2);
    if args.len() == 1 {
        assert(all_reads(before) =~= Seq::empty());
        assert(all_reads(before) + reads(args.last()) =~= reads(args[0]));
    } else {
        assert forall|i: int| 1 <= i < before.len() implies !names_a_field(
            #[trigger] before[i],
        ) by {
            assert(before[i] == args[i]);
        }
        lemma_first_reads(before);
        assert(!names_a_field(args[args.len() - 1]));
        lemma_no_reads(args.last());
        assert(all_reads(before) + Seq::<(Text, bool)>::empty() =~= reads(args[0]));
    }
}

/// What one field leaves.
proof fn lemma_one_field(name: Text, optional: bool)
    ensures
        some_sure(seq![(name, optional)]) == !optional,
        all_optional(Seq::empty(), seq![(name, optional)]) =~= if optional {
            seq![name]
        } else {
            Seq::empty()
        },
{
    let fields = seq![(name, optional)];
    reveal_with_fuel(all_optional, 2);
    assert(fields.drop_last() =~= Seq::empty());
    assert(fields[0] == (name, optional));
}

/// A field with no value is in no text and no network.
proof fn lemma_nothing_there(q: Asked, name: Text, folded: bool, v: Value, texts: Seq<Text>)
    requires
        !there(v),
        is_predicate(name),
        name != "cidrMatch"@ ==> texts.len() == 1,
    ensures
        !index_says(q, name, folded, v, texts),
{
    lemma_none_listed(v);
}

/// What has no value lists nothing that is one.
proof fn lemma_none_listed(v: Value)
    requires
        !there(v),
    ensures
        forall|i: int| 0 <= i < listed(one(v)).len() ==> (#[trigger] listed(one(v))[i]) is Missing,
        forall|i: int| 0 <= i < listed(v).len() ==> (#[trigger] listed(v)[i]) is Missing,
{
}

} // verus!

/// The parts of a pattern of the index: `*` and `?` are wildcards, and `\`
/// before any character is that character, and at the end itself.
#[verus_spec(r =>
    ensures
        parts(r@) == wildcard_shape(pattern@),
)]
fn marks(pattern: &str) -> Vec<Mark> {
    let all = characters(pattern);
    let mut out: Vec<Mark> = Vec::new();
    let mut i = 0;
    proof! {
        assert(all@.skip(0) =~= pattern@);
        assert(parts(out@) + wildcard_shape(pattern@) =~= wildcard_shape(pattern@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == pattern@,
            parts(out@) + wildcard_shape(all@.skip(i as int)) == wildcard_shape(pattern@),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost (before, rest) = (out@, all@.skip(i as int)); }
        proof! {
            assert(rest[0] == all@[i as int]);
            assert(rest.skip(1) =~= all@.skip(i + 1));
            if rest.len() > 1 {
                assert(rest.skip(2) =~= all@.skip(i + 2));
            }
        }
        let mut c = all[i];
        let mut wild = true;
        if c == '\\' && i + 1 < all.len() {
            i += 1;
            c = all[i];
            wild = false;
        }
        let mark = if wild && c == '*' {
            Mark::Run
        } else if wild && c == '?' {
            Mark::One
        } else {
            let mut one = String::new();
            one.push(c);
            proof! { assert(one@ =~= seq![c]); }
            Mark::Is(one)
        };
        proof_decl! { let ghost made = mark; }
        out.push(mark);
        i += 1;
        proof! {
            assert(parts(out@) =~= parts(before).push(crate::glob::part(made)));
            assert(wildcard_shape(rest) =~= seq![crate::glob::part(made)] + wildcard_shape(all@.skip(i as int)));
            assert(parts(out@) + wildcard_shape(all@.skip(i as int)) =~= parts(before) + wildcard_shape(rest));
        }
    }
    proof! {
        assert(all@.skip(all@.len() as int) =~= Seq::empty());
        assert(parts(out@) + wildcard_shape(Seq::<char>::empty()) =~= parts(out@));
    }
    out
}

/// Whether a pattern of the index reads a character of a text as more than itself.
#[verus_spec(r => ensures r == marked(text@))]
fn has_marks(text: &str) -> bool {
    let all = characters(text);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == text@,
            forall|j: int| 0 <= j < i ==> !is_mark(#[trigger] text@[j]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == '*' || all[i] == '?' || all[i] == '\\' {
            proof! { assert(is_mark(text@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// The texts of the arguments after the first, where each is a text.
#[verus_spec(r =>
    requires
        args@.len() >= 1,
    ensures
        r is Some <==> texts_follow(args@),
        r matches Some(all) ==> views(all@) == texts_after(args@),
)]
fn texts_from(args: &[Expr]) -> Option<Vec<String>> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= args@.len(),
            all@.len() == i - 1,
            forall|j: int|
                1 <= j < i ==> ((#[trigger] args@[j]).says matches Says::Text(t) && t@ == all@[j - 1]@),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        let Says::Text(text) = &args[i].says else {
            return None;
        };
        all.push(text.clone());
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < all@.len() implies #[trigger] views(all@)[j] == texts_after(args@)[j] by {
            assert(args@.drop_first()[j] == args@[j + 1]);
        }
        assert(views(all@) =~= texts_after(args@));
    }
    Some(all)
}

/// Whether an argument after the first reads a field.
#[verus_spec(r =>
    requires
        args@.len() >= 1,
    ensures
        r == later_named(args@),
)]
fn later_reads(args: &[Expr]) -> bool {
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= args@.len(),
            forall|j: int| 1 <= j < i ==> !names_a_field(#[trigger] args@[j]),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if reads_a_field(&args[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a network is one that only Elasticsearch reads, `fe80::1%eth0`.
#[verus_spec(r =>
    requires
        args@.len() >= 1,
    ensures
        r == odd_in(args@),
)]
fn odd_network(args: &[Expr]) -> bool {
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= args@.len(),
            forall|j: int|
                1 <= j < i ==> ((#[trigger] args@[j]).says matches Says::Text(t) ==> is_address(
                    own_address(t@),
                )),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        match &args[i].says {
            Says::Text(text) if !addressed(&as_own(text)) => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

/// How a function as a condition is asked.
#[verus_verify]
enum Way<'e> {
    /// A box says it. `true`: it has no answer where no index has what it reads.
    Box(bool),
    /// The index is asked about a field and these texts.
    Index(&'e Expr, Vec<String>),
    /// A script computes it.
    Script(Option<Vec<String>>),
}

impl Lower<'_> {
    /// What Elasticsearch asks in the place of an argument: without a `+` before
    /// it, and without `string()` of a text field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> field_in(*r) == field_in(bare(q, *node)) && (field_in(*r) ==> {
                    &&& *r == bare(q, *node)
                    &&& reads(*node) == reads(*r)
                    &&& type_in(q, *node) == type_in(q, *r)
                    &&& mapped_in(q, *node) == mapped_in(q, *r)
                }),
        decreases node,
    )]
    fn bared<'e>(&self, node: &'e Expr) -> &'e Expr {
        proof! { lemma_parts_smaller(*node); }
        match &node.says {
            Says::Signed { minus: false, of } => {
                let r = self.bared(of);
                proof! {
                    assert(parts_of(*node) =~= seq![**of]);
                    assert forall|q: Asked| #[trigger] mapped_in(q, *node) == mapped_in(q, **of) by {
                        lemma_only_part(q, *node, **of);
                    }
                }
                r
            }
            Says::Call { name, args, .. } if name.as_str() == "string" && args.len() == 1 => {
                let of = self.bared(&args[0]);
                proof! {
                    reveal_with_fuel(all_reads, 2);
                    assert(args@.drop_last() =~= Seq::empty());
                    assert(all_reads(args@) =~= reads(args@[0]));
                    assert(parts_of(*node) =~= seq![args@[0]]);
                    assert forall|q: Asked| #[trigger] mapped_in(q, *node) == mapped_in(q, args@[0]) by {
                        lemma_only_part(q, *node, args@[0]);
                    }
                }
                let text = match &of.says {
                    Says::Field { name, .. } => matches!(self.ty(self.stands_for(name)), Ty::Text),
                    _ => false,
                };
                let r = if text { of } else { node };
                proof! {
                    reveal_strlit("string");
                    reveal_strlit("length");
                    reveal_strlit("indexOf");
                    reveal_strlit("concat");
                    assert("string"@.len() == 6 && "length"@.len() == 6 && "indexOf"@.len() == 7);
                    assert("string"@[0] != "length"@[0]);
                    assert forall|q: Asked, w: World, at: Scope| #![trigger self.fits(q, w, at)]
                        self.fits(q, w, at) implies field_in(*r) == field_in(bare(q, *node)) && (field_in(*r) ==> {
                            &&& *r == bare(q, *node)
                            &&& reads(*node) == reads(*r)
                            &&& type_in(q, *node) == type_in(q, *r)
                            &&& mapped_in(q, *node) == mapped_in(q, *r)
                        }) by {
                        let only = args@[0];
                        assert(node.says matches Says::Call { name: n, args: x, .. } && n@ == "string"@ && x@ == args@);
                        reveal_strlit("substring");
                        reveal_strlit("between");
                        assert(type_in(q, *node) is Text);
                        assert(bare(q, *node) == if type_in(q, only) is Text { bare(q, only) } else { *node });
                        if field_in(*of) {
                            assert(type_in(q, only) == type_in(q, *of));
                            if of.says is Field {
                                assert(type_in(q, *of) is Text <==> text);
                            } else {
                                assert(type_in(q, *of) is Unknown);
                            }
                        }
                    }
                }
                r
            }
            _ => node,
        }
    }

    /// How a function as a condition is asked.
    #[verus_spec(r =>
        ensures
            r matches Way::Index(first, texts) ==> indexable(name@, args@, *first, texts@),
            forall|node: Expr, q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at), call(q, node)]
                (node.says matches Says::Call { name: n, args: x, .. } && n@ == name@ && x@
                    == args@) && self.fits(q, w, at) ==> asked_so(q, node, name@, args@, r),
    )]
    fn way<'e>(&self, name: &str, args: &'e [Expr]) -> Way<'e> {
        proof! {
            reveal_strlit("startsWith");
            reveal_strlit("endsWith");
            reveal_strlit("stringContains");
            reveal_strlit("cidrMatch");
        }
        // Elasticsearch refuses another function here, and other counts of arguments.
        let network = name == "cidrMatch";
        let known =
            network || name == "startsWith" || name == "endsWith" || name == "stringContains";
        if !known || args.len() < 2 || (!network && args.len() != 2) {
            proof! {
                assert forall|node: Expr, q: Asked| #![trigger call(q, node)]
                    (node.says matches Says::Call { name: n, args: x, .. } && n@ == name@ && x@
                        == args@) implies call(q, node) == Some(
                        asked(q, boxed_name(name@, folded_in(node)), node.at)) by {
                    lemma_refused(q, node, name@, folded_in(node), args@);
                }
            }
            return Way::Box(false);
        }
        let first = self.bared(&args[0]);
        let texts = texts_from(args);
        let odd = network && odd_network(args);
        proof! {
            if texts is Some {
                let all = texts->0;
                assert(views(all@).len() == all@.len());
                assert(texts_after(args@).len() == args@.len() - 1);
                assert(views(all@)[0] == all@[0]@);
                assert(args@.drop_first()[0] == args@[1]);
            }
        }
        let way = match &first.says {
            _ if network && is_field(first) && texts.is_none() => Way::Box(false),
            // What no index has gives no answer, also where the rest is a box.
            Says::Field { .. } if odd || (texts.is_none() && !later_reads(args)) => Way::Box(true),
            Says::Field { .. } if texts.is_some() => Way::Index(first, texts.unwrap_or_default()),
            Says::Unnamed(_) => Way::Box(false),
            _ if odd => Way::Box(false),
            _ => Way::Script(texts),
        };
        proof! {
            assert forall|node: Expr, q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at), call(q, node)]
                (node.says matches Says::Call { name: n, args: x, .. } && n@ == name@ && x@
                    == args@) && self.fits(q, w, at) implies asked_so(q, node, name@, args@, way) by {
                let folded = folded_in(node);
                assert(field_in(*first) == field_in(bare(q, args@[0])));
                assert(field_in(*first) ==> *first == bare(q, args@[0]));
                assert(meaning::conditions::allowed(q, name@, args@) <==> !(network && field_in(*first) && !texts_follow(args@)));
                if first.says is Field && !(network && !texts_follow(args@)) {
                    lemma_field_call(q, node, name@, folded, args@, *first);
                } else {
                    lemma_other_call(q, node, name@, folded, args@);
                }
            }
        }
        way
    }

    /// A function as a condition.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Call { name: n, folded: f, args: a } && n@ == name@
                    && f == folded && a@ == args@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, node)),
    )]
    pub(super) fn called(&mut self, name: &str, folded: bool, args: &[Expr]) -> Cond {
        proof_decl! { let ghost a = *self; }
        let way = self.way(name, args);
        proof_decl! { let ghost taken = way; }
        let r = match way {
            Way::Box(nothing) => self.boxed_call(name, folded, args, nothing),
            Way::Index(first, texts) => {
                proof! {
                    reveal_strlit("cidrMatch");
                }
                self.index_call(name, folded, first, &args[1], texts)
            }
            Way::Script(texts) => self.script_call(name, folded, args, texts),
        };
        proof! {
            assert forall|node: Expr, q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, node))]
                (node.says matches Says::Call { name: n, folded: f, args: x } && n@ == name@
                    && f == folded && x@ == args@)
                    && node.at == a.asking && a.fits(q, w, at) && a.merged.is_of(whole)
                    implies answers(w, r, at, meaning::conditions::answer(q, whole, node)) by {
                assert(meaning::conditions::answer(q, whole, node) == call(q, node));
                assert(asked_so(q, node, name@, args@, taken));
            }
        }
        r
    }

    /// A field as a condition: `field == true`.
    #[verus_spec(r =>
        requires
            node.says is Field,
            old(self).asking == node.at,
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, *node))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    ==> answers(w, r, at, meaning::conditions::answer(q, whole, *node)),
    )]
    pub(super) fn field_holds(&mut self, node: &Expr) -> Cond {
        self.start(false);
        proof_decl! { let ghost a = *self; }
        let of = self.value(node);
        proof_decl! { let ghost b = *self; }
        let literal = Literal::Bool(true);
        let holds = equal(&of, &literal, literal.beside(of.ty));
        let r = self.answered(holds, true);
        // The index is asked about `true` beside a date and an address, where it
        // has no answer too.
        let asked_too = matches!(of.ty, Ty::Time | Ty::Ip) && r.has.is_some();
        let r = Cond {
            safe: !asked_too,
            ..r
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope, whole: Expr|
                #![trigger answers(w, r, at, meaning::conditions::answer(q, whole, *node))]
                old(self).fits(q, w, at) && old(self).merged.is_of(whole)
                    implies answers(w, r, at, meaning::conditions::answer(q, whole, *node)) by {
                assert(a.fits(q, w, at) && b.fits(q, w, at));
                let (name, optional) = (field_name(*node), field_optional(*node));
                assert(reads(*node) =~= seq![(name, optional)]);
                lemma_one_field(name, optional);
                assert(views(a.reads.optional@) =~= Seq::<Text>::empty());
                assert(views(b.reads.optional@).len() == b.reads.optional@.len());
                if optional {
                    assert(views(b.reads.optional@) =~= seq![name]);
                    lemma_one_mapped(q, b.reads.optional@, name);
                }
                let v = value_of(q, name);
                let ty = type_in(q, *node);
                let is = is_literal(q.env, q.own, v, ty, Value::Bool(true), beside(Written::Bool(true), ty));
                assert(worth(w, of.term, at, v));
                assert(true_when(w, r.holds, at, is));
                lemma_field_meaning(q, whole, *node);
                if optional && !is_mapped(q, name) && !(ty is Time || ty is Ip) {
                    lemma_true_readings(ty);
                    lemma_none_is(q.env, q.own, v, ty, Value::Bool(true), beside(Written::Bool(true), ty));
                }
                lemma_of_field(q, w, at, r, *node, is);
            }
        }
        r
    }

    /// What the index is asked of a field and some texts.
    #[verus_spec(r =>
        requires
            first.says is Field,
            is_predicate(name@),
            name@ != "cidrMatch"@ ==> texts@.len() == 1,
            texts@.len() >= 1,
            what.says matches Says::Text(t) && t@ == texts@[0]@,
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    of_field(
                        q,
                        *first,
                        index_says(q, name@, folded, value_of(q, field_name(*first)), views(texts@)),
                    ),
                ),
    )]
    fn index_call(
        &mut self,
        name: &str,
        folded: bool,
        first: &Expr,
        what: &Expr,
        texts: Vec<String>,
    ) -> Cond {
        self.start(false);
        proof_decl! { let ghost (a, words) = (*self, views(texts@)); }
        let holds = self.index_holds(name, folded, first, what, texts);
        proof_decl! { let ghost b = *self; }
        let r = self.answered(holds, true);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(w, r, at, of_field(q, *first,
                    index_says(q, name@, folded, value_of(q, field_name(*first)), words))) by {
                assert(a.fits(q, w, at) && b.fits(q, w, at));
                let (field, optional) = (field_name(*first), field_optional(*first));
                assert(reads(*first) =~= seq![(field, optional)]);
                lemma_one_field(field, optional);
                assert(views(a.reads.optional@) =~= Seq::<Text>::empty());
                assert(views(b.reads.optional@) == all_optional(Seq::empty(), seq![(field, optional)]));
                assert(views(b.reads.optional@).len() == b.reads.optional@.len());
                if optional {
                    assert(views(b.reads.optional@) =~= seq![field]);
                    lemma_one_mapped(q, b.reads.optional@, field);
                }
                let v = value_of(q, field);
                let is = index_says(q, name@, folded, v, words);
                if optional && !is_mapped(q, field) {
                    lemma_nothing_there(q, name@, folded, v, words);
                }
                lemma_of_field(q, w, at, r, *first, is);
            }
        }
        r
    }

    /// Whether what the index is asked of a field and some texts holds. `what`
    /// is the first of the texts as the query writes it.
    #[verus_spec(r =>
        requires
            first.says is Field,
            is_predicate(name@),
            name@ != "cidrMatch"@ ==> texts@.len() == 1,
            texts@.len() >= 1,
            what.says matches Says::Text(t) && t@ == texts@[0]@,
            old(self).reads.script is None,
        ensures
            went_on(*old(self), *final(self), reads(*first)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(
                    w,
                    r,
                    at,
                    index_says(q, name@, folded, value_of(q, field_name(*first)), views(texts@)),
                ),
    )]
    fn index_holds(
        &mut self,
        name: &str,
        folded: bool,
        first: &Expr,
        what: &Expr,
        texts: Vec<String>,
    ) -> Predicate {
        proof_decl! { let ghost (a, words) = (*self, views(texts@)); }
        proof! {
            reveal_strlit("startsWith");
            reveal_strlit("endsWith");
            reveal_strlit("stringContains");
            reveal_strlit("cidrMatch");
            assert("startsWith"@.len() == 10 && "endsWith"@.len() == 8 && "stringContains"@.len() == 14
                && "cidrMatch"@.len() == 9);
        }
        let of = self.value(first).term;
        proof_decl! { let ghost b = *self; }
        // The index reads more networks than a module, and was asked of those.
        if name == "cidrMatch" {
            let r = in_networks(&of, texts, true);
            proof! {
                let field = field_name(*first);
                assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                    a.fits(q, w, at) implies true_when(w, r, at, index_says(q, name@, folded, value_of(q, field), words)) by {
                    assert(worth(w, of, at, value_of(q, field)));
                }
            }
            return r;
        }
        let case = if folded { Case::Ascii } else { Case::Exact };
        // For these the index is asked for a pattern with the text in it, whose
        // wildcards it reads.
        proof_decl! { let ghost text = texts@[0]@; }
        proof! { assert(words[0] == text); }
        if name != "startsWith" && has_marks(&texts[0]) {
            let mut pattern = "*".to_owned();
            pattern.push_str(&texts[0]);
            if name != "endsWith" {
                pattern.push('*');
            }
            proof! {
                reveal_strlit("*");
                assert(name@ != "endsWith"@ ==> pattern@ =~= "*"@ + text + "*"@);
                assert(name@ == "endsWith"@ ==> pattern@ =~= "*"@ + text);
            }
            let asked_for = marks(&pattern);
            let r = like(&of, &asked_for, case);
            proof! {
                let field = field_name(*first);
                assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                    a.fits(q, w, at) implies true_when(w, r, at, index_says(q, name@, folded, value_of(q, field), words)) by {
                    let v = value_of(q, field);
                    assert(worth(w, of, at, v));
                    assert(true_when(w, r, at, is_like(v, wildcard_shape(pattern@), case)));
                }
            }
            return r;
        }
        let op = if name == "startsWith" {
            Op::Prefix(Choice::of(case))
        } else if name == "endsWith" {
            Op::Suffix(Choice::of(case))
        } else {
            Op::Contains(Choice::of(case))
        };
        let what = self.value(what).term;
        proof_decl! { let ghost (of_is, what_is, op_is) = (of, what, op); }
        let r = test(of, op, vec![what]);
        proof! {
            let field = field_name(*first);
            assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                a.fits(q, w, at) implies true_when(w, r, at, index_says(q, name@, folded, value_of(q, field), words)) by {
                let v = value_of(q, field);
                let said = Value::Str(text);
                assert(b.fits(q, w, at));
                assert(worth(w, of_is, at, v));
                assert(worth(w, what_is, at, said));
                let asks = if name@ == "startsWith"@ {
                    means::Op::Prefix
                } else if name@ == "endsWith"@ {
                    means::Op::Suffix
                } else {
                    means::Op::Contains
                };
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    at,
                    one_meets(w.env, w.module.tokenizers, asks, case, v, seq![said]),
                ) by {
                    case.lemma_reads();
                    lemma_tests_tell(w, p, of_is, op_is, seq![what_is], at, v, seq![said]);
                }
                if name@ == "endsWith"@ {
                    assert(!marked(text));
                    lemma_plain_pattern(w.env, w.module.tokenizers, v, text, case, false);
                } else if name@ == "stringContains"@ {
                    assert(!marked(text));
                    lemma_plain_pattern(w.env, w.module.tokenizers, v, text, case, true);
                }
            }
        }
        r
    }

    /// A call that a box says. `nothing` says that it has no answer where every
    /// field it reads is optional and without a mapping.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> answers(
                    w,
                    r,
                    at,
                    boxed_answer(
                        q,
                        all_reads(args@),
                        nothing,
                        asked(q, boxed_name(name@, folded), old(self).asking),
                    ),
                ),
    )]
    fn boxed_call(&mut self, name: &str, folded: bool, args: &[Expr], nothing: bool) -> Cond {
        self.start(false);
        proof_decl! { let ghost a = *self; }
        let holds = self.boxed_predicate(name, folded, args);
        proof_decl! { let ghost b = *self; }
        let of = self.answered(holds, nothing);
        // A box holds also where the condition has no answer.
        let r = Cond {
            safe: of.has.is_none(),
            ..of
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies answers(w, r, at, boxed_answer(q, all_reads(args@), nothing, asked(q, boxed_name(name@, folded), old(self).asking))) by {
                assert(a.fits(q, w, at) && b.fits(q, w, at));
                let is = asked(q, boxed_name(name@, folded), old(self).asking);
                let optional = all_optional(Seq::empty(), all_reads(args@));
                assert(views(a.reads.optional@) =~= Seq::<Text>::empty());
                assert(views(b.reads.optional@) == optional);
                assert(true_when(w, r.holds, at, is));
                assert(views(b.reads.optional@).len() == b.reads.optional@.len());
                let some = exists|i: int| 0 <= i < optional.len() && is_mapped(q, #[trigger] optional[i]);
                if some {
                    let i = choose|i: int| 0 <= i < optional.len() && is_mapped(q, #[trigger] optional[i]);
                    assert(views(b.reads.optional@)[i] == b.reads.optional@[i]@);
                    assert(is_mapped(q, b.reads.optional@[i]@));
                }
                if any_mapped(q, b.reads.optional@) {
                    let i = choose|i: int| 0 <= i < b.reads.optional@.len() && is_mapped(q, #[trigger] b.reads.optional@[i]@);
                    assert(views(b.reads.optional@)[i] == b.reads.optional@[i]@);
                    assert(is_mapped(q, optional[i]));
                }
                assert(r.has is Some <==> nothing && !some_sure(all_reads(args@)) && optional.len() > 0);
                if r.has is Some {
                    assert(true_when(w, r.has->0, at, some));
                }
            }
        }
        r
    }

    /// The box of a call, after what its arguments read.
    #[verus_spec(r =>
        requires
            old(self).reads.script is None,
        ensures
            went_on(*old(self), *final(self), all_reads(args@)),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(
                    w,
                    r,
                    at,
                    asked(q, boxed_name(name@, folded), old(self).asking),
                ),
    )]
    fn boxed_predicate(&mut self, name: &str, folded: bool, args: &[Expr]) -> Predicate {
        let mut i = 0;
        proof! {
            assert(args@.take(0) =~= Seq::empty());
            reveal_with_fuel(all_reads, 1);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                went_on(*old(self), *self, all_reads(args@.take(i as int))),
                self.reads.script is None,
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost before = *self; }
            self.value(&args[i]);
            proof! {
                let done = all_reads(args@.take(i as int));
                lemma_fields_add(views(old(self).reads.optional@), renamed_in(*old(self)), done, reads(args@[i as int]));
                assert(args@.take(i + 1).drop_last() =~= args@.take(i as int));
                assert(all_reads(args@.take(i + 1)) == done + reads(args@[i as int]));
            }
            i += 1;
        }
        let mut full = name.to_owned();
        if folded {
            full.push('~');
        }
        proof! {
            reveal_strlit("~");
            assert(full@ =~= boxed_name(name@, folded));
            assert(args@.take(args@.len() as int) =~= args@);
        }
        let r = self.boxed_part(&full);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(w, r, at, asked(q, boxed_name(name@, folded), old(self).asking)) by {
                assert(self.fits(q, w, at));
            }
        }
        r
    }

    /// A condition that a script computes.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope|
                #![trigger answers(w, r, at, meaning::conditions::script_call(q, node))]
                (node.says matches Says::Call { name: n, folded: f, args: a } && n@ == name@
                    && f == folded && a@ == args@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    ==> answers(w, r, at, meaning::conditions::script_call(q, node)),
    )]
    fn script_call(
        &mut self,
        name: &str,
        folded: bool,
        args: &[Expr],
        texts: Option<Vec<String>>,
    ) -> Cond {
        self.start(true);
        proof_decl! { let ghost a = *self; }
        let holds = self.script_holds(name, folded, args, texts.as_ref());
        proof_decl! { let ghost (b, said) = (*self, holds); }
        let of = self.answered(holds, true);
        proof_decl! { let ghost (c, answered) = (*self, of); }
        let parts = references(args);
        let of = self.of_constants(of, parts.as_slice(), false);
        proof_decl! { let ghost (d, settled) = (*self, of); }
        // A script also answers where no index has what it reads, if every
        // argument has a value nonetheless: `substring("abc", ?gone)` is `abc`.
        let computes = computes_from_a_field(args);
        let r = match of.has {
            Some(has) if computes => {
                let there = self.computed_anyway(args);
                Cond {
                    holds: of.holds,
                    has: Some(any_of(vec![has, there])),
                    safe: false,
                }
            }
            has => Cond { has, ..of },
        };
        proof! {
            assert forall|node: Expr, q: Asked, w: World, at: Scope|
                #![trigger answers(w, r, at, meaning::conditions::script_call(q, node))]
                (node.says matches Says::Call { name: n, folded: f, args: x } && n@ == name@
                    && f == folded && x@ == args@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    implies answers(w, r, at, meaning::conditions::script_call(q, node)) by {
                assert(a.fits(q, w, at) && b.fits(q, w, at) && c.fits(q, w, at) && d.fits(q, w, at));
                let read = all_reads(args@);
                let holds = exists|picks: Seq<Value>| #[trigger]
                    runs_and_holds(q, node.at, name@, folded, args@, picks);
                let hold = held_by(q, node.at, name@, folded, args@);
                let bounds = b.reads.script->0@;
                assert(chain::answers(q, w, at, bounds, read, said, hold));
                assert(true_when(w, answered.holds, at, exists|picks: Seq<Value>| #[trigger]
                    are_picks(q, read, picks) && hold(picks)));
                assert((exists|picks: Seq<Value>| #[trigger]
                    are_picks(q, read, picks) && hold(picks)) == holds) by {
                    if holds {
                        let picks = choose|picks: Seq<Value>| #[trigger]
                            runs_and_holds(q, node.at, name@, folded, args@, picks);
                        assert(are_picks(q, read, picks) && hold(picks));
                    }
                    if exists|picks: Seq<Value>| #[trigger] are_picks(q, read, picks) && hold(picks) {
                        let picks = choose|picks: Seq<Value>| #[trigger]
                            are_picks(q, read, picks) && hold(picks);
                        assert(runs_and_holds(q, node.at, name@, folded, args@, picks));
                    }
                }
                let of = parts@;
                lemma_some_names(args@);
                assert(one_names(of) <==> some_names(args@)) by {
                    if one_names(of) {
                        let i = choose|i: int| 0 <= i < of.len() && names_a_field(*#[trigger] of[i]);
                        assert(names_a_field(args@[i]));
                    }
                    if some_names(args@) {
                        let i = choose|i: int| 0 <= i < args@.len() && names_a_field(#[trigger] args@[i]);
                        assert(*of[i] == args@[i]);
                    }
                }
                let answer = meaning::conditions::script_call(q, node);
                if !some_names(args@) {
                    assert(!computes) by {
                        if computes {
                            let i = choose|i: int| 0 <= i < args@.len() && !((#[trigger] args@[i]).says is Field) && names_a_field(args@[i]);
                        }
                    }
                    assert(some_lack(q, of) <==> exists|i: int| 0 <= i < args@.len() && !there(#[trigger] constant(q, args@[i]))) by {
                        if some_lack(q, of) {
                            let i = choose|i: int| 0 <= i < of.len() && #[trigger] lacking(q, of, i);
                            assert(!there(constant(q, args@[i])));
                        }
                        if exists|i: int| 0 <= i < args@.len() && !there(#[trigger] constant(q, args@[i])) {
                            let i = choose|i: int| 0 <= i < args@.len() && !there(#[trigger] constant(q, args@[i]));
                            assert(lacking(q, of, i));
                        }
                    }
                    assert(answer == constant_answer(q, of, false, holds));
                } else {
                    assert(settled == answered);
                    assert(views(a.reads.optional@) =~= Seq::<Text>::empty());
                    let optional = b.reads.optional@;
                    assert(views(optional).len() == optional.len());
                    lemma_unmapped_reads(q, read, optional);
                    let exists_values = exists|picks: Seq<Value>| #[trigger]
                        runs_with_values(q, args@, picks);
                    let unmapped = none_mapped(q, read);
                    assert(answer == if unmapped && !exists_values { None } else { Some(holds) });
                    if !computes && unmapped {
                        assert(!exists_values && !holds) by {
                            assert forall|picks: Seq<Value>| !#[trigger] script_runs(q, args@, picks) by {
                                lemma_bare_fields(q, args@, picks, args@.len());
                            }
                            if exists_values {
                                let picks = choose|picks: Seq<Value>| #[trigger]
                                    runs_with_values(q, args@, picks);
                                assert(script_runs(q, args@, picks));
                            }
                            if holds {
                                let picks = choose|picks: Seq<Value>| #[trigger]
                                    runs_and_holds(q, node.at, name@, folded, args@, picks);
                                assert(script_runs(q, args@, picks));
                            }
                        }
                    }
                }
            }
        }
        r
    }

    /// Whether a script computes a value of every argument.
    #[verus_spec(r =>
        requires
            args@.len() >= 1,
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(
                    w,
                    r,
                    at,
                    exists|picks: Seq<Value>| #[trigger] runs_with_values(q, args@, picks),
                ),
    )]
    fn computed_anyway(&mut self, args: &[Expr]) -> Predicate {
        self.start(true);
        proof_decl! { let ghost a = *self; }
        let values = self.values(args);
        proof_decl! { let ghost b = *self; }
        let mut there_are: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values@.len(),
                there_are@.len() == i,
                forall|k: int, p: means::Predicate|
                    #![trigger says(there_are@[k].formal(), p)]
                    0 <= k < i && says(there_are@[k].formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                        && says_term(values@[k].term.formal(), x) && empty == means::Choice::Set(false)),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            there_are.push(Predicate::present(values[i].term.again()));
            i += 1;
        }
        proof_decl! { let ghost each = there_are@; }
        let holds = Predicate::all(there_are);
        proof_decl! { let ghost all = holds; }
        let r = self.answered(holds, false);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(w, r.holds, at, exists|picks: Seq<Value>| #[trigger]
                    runs_with_values(q, args@, picks)) by {
                assert(a.fits(q, w, at) && b.fits(q, w, at));
                let terms = terms_of(values@);
                let read = all_reads(args@);
                let hold = |picks: Seq<Value>| {
                    &&& !some_argument_stops(q, args@, picks, false, args@.len())
                    &&& forall|k: int| 0 <= k < args@.len() ==> there(#[trigger] all_worked(q, args@, picks)[k])
                };
                assert forall|here: Scope, picks: Seq<Value>|
                    #![trigger each_worth(w, terms, here, all_worked(q, args@, picks))]
                    here.row == at.row && each_worth(w, terms, here, all_worked(q, args@, picks))
                        && !some_argument_stops(q, args@, picks, false, args@.len())
                    implies true_when(w, all, here, hold(picks)) by {
                    let found = all_worked(q, args@, picks);
                    assert forall|p: means::Predicate| #[trigger] says(all.formal(), p) implies tells(w, p, here, hold(picks)) by {
                        let ps = p->All_0;
                        let each_one = Seq::new(found.len(), |k: int| there(found[k]));
                        assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], here, each_one[k]) by {
                            assert(says(each[k].formal(), ps[k]));
                            assert(terms[k] == values@[k].term);
                            assert(worth(w, terms[k], here, found[k]));
                            lemma_present_value(w, ps[k], values@[k].term, here, found[k]);
                        }
                        lemma_all_tells(w, ps, here, each_one);
                        assert((forall|k: int| 0 <= k < each_one.len() ==> each_one[k]) == hold(picks)) by {
                            if forall|k: int| 0 <= k < each_one.len() ==> each_one[k] {
                                assert forall|k: int| 0 <= k < args@.len() implies there(#[trigger] found[k]) by {
                                    assert(each_one[k]);
                                }
                            }
                        }
                    }
                }
                lemma_values_ran(a, b, args@, values@, q, w, at, all, hold);
                assert((exists|picks: Seq<Value>| #[trigger] are_picks(q, read, picks) && hold(picks))
                    == (exists|picks: Seq<Value>| #[trigger] runs_with_values(q, args@, picks))) by {
                    if exists|picks: Seq<Value>| #[trigger] are_picks(q, read, picks) && hold(picks) {
                        let picks = choose|picks: Seq<Value>| #[trigger]
                            are_picks(q, read, picks) && hold(picks);
                        assert(runs_with_values(q, args@, picks));
                    }
                    if exists|picks: Seq<Value>| #[trigger] runs_with_values(q, args@, picks) {
                        let picks = choose|picks: Seq<Value>| #[trigger]
                            runs_with_values(q, args@, picks);
                        assert(are_picks(q, read, picks) && hold(picks));
                    }
                }
            }
        }
        r.holds
    }

    /// Whether what a script asks of the values of a call holds.
    #[verus_spec(r =>
        requires
            is_predicate(name@),
            args@.len() >= 2,
            name@ != "cidrMatch"@ ==> args@.len() == 2,
            texts is Some <==> texts_follow(args@),
            texts matches Some(all) ==> views(all@) == texts_after(args@),
            old(self).reads.script matches Some(before) && before@.len() == 0,
            !old(self).reads.places,
            !old(self).reads.sure,
            old(self).reads.optional@.len() == 0,
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            final(self).reads.sure == some_sure(all_reads(args@)),
            views(final(self).reads.optional@) == all_optional(Seq::empty(), all_reads(args@)),
            final(self).reads.script is Some,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> chain::of_fields(q, at, final(self).reads.script->0@, all_reads(args@))
                    && chain::answers(q, w, at, final(self).reads.script->0@, all_reads(args@), r,
                        held_by(q, old(self).asking, name@, folded, args@)),
    )]
    fn script_holds(
        &mut self,
        name: &str,
        folded: bool,
        args: &[Expr],
        texts: Option<&Vec<String>>,
    ) -> Predicate {
        proof! {
            reveal_strlit("startsWith");
            reveal_strlit("endsWith");
            reveal_strlit("stringContains");
            reveal_strlit("cidrMatch");
            assert("startsWith"@.len() == 10 && "endsWith"@.len() == 8 && "stringContains"@.len() == 14
                && "cidrMatch"@.len() == 9);
            assert(views(old(self).reads.optional@) =~= Seq::<Text>::empty());
        }
        proof_decl! { let ghost a = *self; }
        let values = self.values(args);
        proof_decl! { let ghost (b, given) = (*self, values@); }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] a.fits(q, w, at) implies b.fits(q, w, at) by {}
        }
        // A script finds an empty text in none.
        let contains = name == "stringContains";
        proof! {
            if texts is Some {
                assert(views(texts->0@).len() == texts->0@.len());
                assert(texts_after(args@).len() == args@.len() - 1);
            }
        }
        let none_sought = match texts {
            Some(texts) => texts[0].as_str() == "",
            None => false,
        };
        if contains && none_sought {
            self.s
                .leave_out(args[0].at, "a script finds an empty text in none");
            let r = Predicate::literal(Truth::False);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                    a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                        && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                            held_by(q, a.asking, name@, folded, args@)) by {
                    let hold = held_by(q, a.asking, name@, folded, args@);
                    let all = texts->0@;
                    assert(views(all)[0] == all[0]@);
                    assert(args@.drop_first()[0] == args@[1]);
                    reveal_strlit("");
                    assert(all[0]@ =~= Seq::empty());
                    assert forall|picks: Seq<Value>| !#[trigger] hold(picks) by {
                        let found = all_worked(q, args@, picks);
                        lemma_two_values(q, args@, picks);
                        assert(found[1] == Value::Str(Seq::empty()));
                        lemma_empty_is_empty(q);
                    }
                    assert forall|here: Scope, picks: Seq<Value>|
                        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args@, picks))]
                        here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args@, picks))
                        implies true_when(w, r, here, hold(picks)) by {
                        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, hold(picks)) by {
                            lemma_literal_tells(w, Truth::False, here);
                        }
                    }
                    lemma_values_ran(a, b, args@, given, q, w, at, r, hold);
                }
            }
            return r;
        }
        if name == "cidrMatch" {
            let Some(networks) = texts else {
                let mut full = name.to_owned();
                if folded {
                    full.push('~');
                }
                proof! {
                    reveal_strlit("~");
                    assert(full@ =~= boxed_name(name@, folded));
                }
                let r = self.boxed_part(&full);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                        a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                            && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                                held_by(q, a.asking, name@, folded, args@)) by {
                        let hold = held_by(q, a.asking, name@, folded, args@);
                        assert forall|here: Scope, picks: Seq<Value>|
                            #![trigger each_worth(w, terms_of(given), here, all_worked(q, args@, picks))]
                            here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args@, picks))
                                && !some_argument_stops(q, args@, picks, false, args@.len())
                            implies true_when(w, r, here, hold(picks)) by {
                            assert(b.fits(q, w, here));
                        }
                        lemma_values_ran(a, b, args@, given, q, w, at, r, hold);
                    }
                }
                return r;
            };
            let mut asked_for: Vec<String> = Vec::new();
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= networks@.len(),
                    asked_for@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] asked_for@[k])@ == networks@[k]@,
                decreases networks@.len() - i,
            ))]
            while i < networks.len() {
                asked_for.push(networks[i].clone());
                i += 1;
            }
            proof_decl! { let ghost words = asked_for@; }
            let r = in_networks(&values[0].term, asked_for, true);
            proof! {
                assert(views(words) =~= views(networks@));
                assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                    a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                        && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                            held_by(q, a.asking, name@, folded, args@)) by {
                    let hold = held_by(q, a.asking, name@, folded, args@);
                    assert forall|here: Scope, picks: Seq<Value>|
                        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args@, picks))]
                        here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args@, picks))
                            && !some_argument_stops(q, args@, picks, false, args@.len())
                        implies true_when(w, r, here, hold(picks)) by {
                        let found = all_worked(q, args@, picks);
                        lemma_worked_texts(q, args@, picks);
                        assert(views(networks@) =~= found.skip(1).map_values(|v: Value| as_text(v)->0)) by {
                            assert(views(networks@).len() == args@.len() - 1);
                            assert forall|k: int| 0 <= k < args@.len() - 1 implies #[trigger] views(networks@)[k]
                                == as_text(found[k + 1])->0 by {
                                assert(args@.drop_first()[k] == args@[k + 1]);
                                lemma_as_text(said_text(args@[k + 1]));
                            }
                        }
                        assert(terms_of(given)[0] == values@[0].term);
                        assert(worth(w, values@[0].term, here, found[0]));
                    }
                    lemma_values_ran(a, b, args@, given, q, w, at, r, hold);
                }
            }
            return r;
        }
        let mut of = values[0].term.again();
        let mut what = values[1].term.again();
        proof_decl! { let ghost (source, sought) = (of, what); }
        // With `~` a script writes both in lower case, as Java does.
        if folded {
            of = in_lower_case(of);
            what = in_lower_case(what);
        }
        let op = if name == "startsWith" {
            Op::Prefix(Case::Exact.into())
        } else if name == "endsWith" {
            Op::Suffix(Case::Exact.into())
        } else {
            Op::Contains(Case::Exact.into())
        };
        proof_decl! { let ghost (of_is, what_is, op_is) = (of, what, op); }
        let found = test(of, op, vec![what]);
        proof_decl! { let ghost first = found; }
        // A script finds an empty text in none, also one that it computed.
        proof_decl! { let ghost mut empty: Option<(Predicate, Term)> = None; }
        let r = if contains && texts.is_none() {
            let nothing = Term::text("");
            proof_decl! { let ghost written_empty = nothing; }
            let none = test(values[1].term.again(), Op::Eq(None), vec![nothing]);
            proof! { empty = Some((none, written_empty)); }
            let both = vec![found, negated(none)];
            Predicate::all(both)
        } else {
            found
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                    && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                        held_by(q, a.asking, name@, folded, args@)) by {
                let hold = held_by(q, a.asking, name@, folded, args@);
                assert forall|here: Scope, picks: Seq<Value>|
                    #![trigger each_worth(w, terms_of(given), here, all_worked(q, args@, picks))]
                    here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args@, picks))
                        && !some_argument_stops(q, args@, picks, false, args@.len())
                    implies true_when(w, r, here, hold(picks)) by {
                    let found_of = all_worked(q, args@, picks);
                    assert(terms_of(given)[0] == source && terms_of(given)[1] == sought);
                    assert(worth(w, source, here, found_of[0]) && worth(w, sought, here, found_of[1]));
                    assert(plainly(source.formal()) && plainly(sought.formal()));
                    let s = compared_in_script(folded, found_of[0]);
                    let t = compared_in_script(folded, found_of[1]);
                    if folded {
                        lemma_lowered_worth(w, source, of_is, here, found_of[0]);
                        lemma_lowered_worth(w, sought, what_is, here, found_of[1]);
                    }
                    assert(worth(w, of_is, here, s) && worth(w, what_is, here, t));
                    let asks = if name@ == "startsWith"@ {
                        means::Op::Prefix
                    } else if name@ == "endsWith"@ {
                        means::Op::Suffix
                    } else {
                        means::Op::Contains
                    };
                    lemma_test_says(q, w, first, of_is, op_is, what_is, here, s, t, asks);
                    if name@ == "stringContains"@ {
                        if texts is None {
                            let (none, nothing) = empty->0;
                            let unsought = Value::Str(Seq::empty());
                            reveal_strlit("");
                            assert(""@ =~= Seq::<char>::empty());
                            let is = test_says(q, means::Op::Eq, found_of[1], unsought);
                            assert(worth(w, nothing, here, unsought)) by {
                                lemma_text_worth(w, nothing, here, ""@);
                            }
                            lemma_test_says(q, w, none, sought, Op::Eq(None), nothing, here, found_of[1], unsought, means::Op::Eq);
                            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, hold(picks)) by {
                                let ps = p->All_0;
                                let both = seq![test_says(q, means::Op::Contains, s, t), !is];
                                assert(says(first.formal(), ps[0]));
                                let inner = *(*ps[1]->Not_0)->Settle_0;
                                assert(says(none.formal(), inner));
                                lemma_not_tells(w, inner, here, is);
                                assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], here, both[k]) by {}
                                lemma_all_tells(w, ps, here, both);
                                assert((forall|k: int| 0 <= k < both.len() ==> both[k]) == (both[0] && both[1]));
                            }
                        } else {
                            assert(args@.drop_first()[0] == args@[1]);
                            assert(views(texts->0@)[0] == texts->0@[0]@);
                            reveal_strlit("");
                            assert(texts->0@[0]@ != ""@);
                            assert(texts->0@[0]@.len() > 0);
                            assert(found_of[1] == Value::Str(said_text(args@[1]))) by {
                                lemma_two_values(q, args@, picks);
                            }
                            lemma_not_empty(q, said_text(args@[1]));
                        }
                    }
                }
                lemma_values_ran(a, b, args@, given, q, w, at, r, hold);
            }
        }
        r
    }
}

/// Each argument by itself, as `of_constants` takes them.
#[verus_spec(r =>
    ensures
        r@.len() == args@.len(),
        forall|i: int| 0 <= i < args@.len() ==> *#[trigger] r@[i] == args@[i],
)]
fn references(args: &[Expr]) -> Vec<&Expr> {
    let mut all: Vec<&Expr> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> *#[trigger] all@[k] == args@[k],
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        all.push(&args[i]);
        i += 1;
    }
    all
}

/// Whether an argument computes something from a field: it is no field itself.
#[verus_spec(r =>
    ensures
        r <==> exists|i: int|
            0 <= i < args@.len() && !((#[trigger] args@[i]).says is Field) && names_a_field(args@[i]),
)]
fn computes_from_a_field(args: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            forall|k: int|
                0 <= k < i ==> (#[trigger] args@[k]).says is Field || !names_a_field(args@[k]),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if !matches!(args[i].says, Says::Field { .. }) && reads_a_field(&args[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// A text in lower case as Java writes it, every letter of it.
#[verus_spec(r =>
    ensures
        made_call(r, lower_full(), seq![of]),
        plainly(r.formal()),
)]
fn in_lower_case(of: Term) -> Term {
    proof_decl! { let ghost given = seq![of]; }
    let args = vec![of];
    proof! { assert(args@ =~= given); }
    let call = Term::call("lower", args);
    proof_decl! { let ghost first = call; }
    let r = call.with("case", Case::Full);
    proof! { lemma_lower_made(first, r, given); }
    r
}

verus! {

spec fn lower_full() -> means::Function {
    means::Function::Lower { case: means::Choice::Set(Folding::Full) }
}

proof fn lemma_lower_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("lower"@, each(args)),
        put_in(first.formal(), "case"@, formal::Json::Str("full"@), r.formal()),
    ensures
        made_call(r, lower_full(), args),
        plainly(r.formal()),
{
    reveal_strlit("case");
    reveal_strlit("full");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("row");
    reveal_strlit("lower");
    let v = formal::Json::Str("full"@);
    lemma_calls("lower"@, each(args));
    lemma_option(first.formal(), "lower"@, each(args), "case"@, v, r.formal());
    lemma_plain_with(first.formal(), "lower"@, each(args), "case"@, v, r.formal());
    lemma_word(Folding::Full, v);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == lower_full() && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "lower"@, each(args), x);
        reveal(function_form);
        reveal(lower_form);
    }
}

/// The lower case of a value is that of its text.
proof fn lemma_lowered_worth(w: World, of: Term, r: Term, at: Scope, v: Value)
    requires
        made_call(r, lower_full(), seq![of]),
        worth(w, of, at, v),
    ensures
        worth(w, r, at, compared_in_script(true, v)),
{
    let out = compared_in_script(true, v);
    lemma_one_is_settled(v);
    let given = seq![v];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![one(v)]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        opentide_semantics::function::call(w.env, lower_full(), given, false, inner) == Ok::<
            Value,
            Stop,
        >(out) by {
        reveal(opentide_semantics::function::call);
        reveal(opentide_semantics::function::function);
        if some_missing(args) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is Missing;
            assert(i == 0);
        } else if some_list(args, 0) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is List;
            assert(i == 0);
        } else {
            assert(!(args[0] is Missing) && !(args[0] is List));
        }
    }
    lemma_call_worth(w, r, lower_full(), seq![of], at, given, out);
}

/// A test is true of two values exactly where the semantics of a test says so.
proof fn lemma_test_gives(w: World, p: means::Test, at: Scope, v: Value, other: Value)
    requires
        gives(w, p.test, at, v),
        p.values.len() == 1,
        gives(w, p.values[0], at, other),
    ensures
        tells(
            w,
            means::Predicate::Test(p),
            at,
            tested_by(w.env, w.module.tokenizers, p, v, seq![other]) is True,
        ),
{
    reveal(tells);
    reveal(gives);
    let values = seq![other];
    let holds = tested_by(w.env, w.module.tokenizers, p, v, values) is True;
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Test(p),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Test(p), here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, p.values, here.part(1));
        lemma_each(values.len(), f);
        assert forall|i: int| 0 <= i < values.len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1).part(i as nat), at));
            assert(gives(w, p.values[i], at, values[i]));
        }
        if let Ok(of) = opentide_semantics::env::each(values.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
                assert(alike(here.part(1).part(i as nat), at));
                assert(gives(w, p.values[i], at, values[i]));
            }
            assert(of =~= values);
        }
    }
}

/// What a test compares with is read from its operator and its options alone,
/// not from the terms it was written with.
proof fn lemma_test_alike(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    r: means::Test,
    v: Value,
    values: Seq<Value>,
)
    requires
        r == (means::Test { test: r.test, values: r.values, ..p }),
    ensures
        tested_by(e, own, p, v, values) == tested_by(e, own, r, v, values),
{
    assert forall|a: Value, b: Value| #[trigger] compare(e, own, p, a, b) == compare(e, own, r, a, b) by {}
}

/// A test made of an operator on two terms says what [`test_says`] does.
proof fn lemma_test_says(
    q: Asked,
    w: World,
    r: Predicate,
    of: Term,
    op: Op,
    value: Term,
    at: Scope,
    a: Value,
    b: Value,
    asks: means::Op,
)
    requires
        w.env == q.env,
        w.module.tokenizers == q.own,
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> tests(p, of, op, seq![value]),
        worth(w, of, at, a),
        worth(w, value, at, b),
        forall|o: means::Op| #[trigger] op_says(op, o) ==> o == asks,
        forall|c: means::Choice<Folding>| #[trigger] case_says(op, c) ==> c == means::Choice::Set(Folding::Exact),
    ensures
        true_when(w, r, at, test_says(q, asks, a, b)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        test_says(q, asks, a, b),
    ) by {
        let t = p->Test_0;
        assert(tests(p, of, op, seq![value]));
        assert(says_term(value.formal(), t.values[0])) by {
            assert(seq![value][0] == value);
        }
        assert(gives(w, t.test, at, a));
        assert(gives(w, t.values[0], at, b));
        lemma_test_gives(w, t, at, a, b);
        let same = plain(asks, Folding::Exact);
        assert(op_says(op, t.op));
        assert(case_says(op, t.case));
        lemma_test_alike(q.env, q.own, same, t, a, seq![b]);
    }
}

/// `present` of what a term gives tells whether that is a value.
proof fn lemma_present_value(w: World, p: means::Predicate, of: Term, at: Scope, v: Value)
    requires
        p matches means::Predicate::Present(x, empty) && says_term(of.formal(), x) && empty
            == means::Choice::Set(false),
        worth(w, of, at, v),
    ensures
        tells(w, p, at, there(v)),
{
    lemma_present_tells(w, p->Present_0, at, v);
}

/// An empty text is the empty text.
proof fn lemma_empty_is_empty(q: Asked)
    ensures
        test_says(q, means::Op::Eq, Value::Str(Seq::empty()), Value::Str(Seq::empty())),
{
    let v = Value::Str(Seq::<char>::empty());
    let p = plain(means::Op::Eq, Folding::Exact);
    lemma_compared(seq![v]);
    let each_one = seq![v].map_values(|x: Value| compare(q.env, q.own, p, v, x));
    assert(each_one =~= seq![opentide_semantics::truth::Truth::True]);
    assert(each_one[0] is True);
}

/// A text with a letter in it is not the empty one.
proof fn lemma_not_empty(q: Asked, text: Text)
    requires
        text.len() > 0,
    ensures
        !test_says(q, means::Op::Eq, Value::Str(text), Value::Str(Seq::empty())),
{
    let v = Value::Str(text);
    let empty = Value::Str(Seq::<char>::empty());
    let p = plain(means::Op::Eq, Folding::Exact);
    lemma_compared(seq![empty]);
    let each_one = seq![empty].map_values(|x: Value| compare(q.env, q.own, p, v, x));
    assert(compare(q.env, q.own, p, v, empty) is False);
    assert(each_one =~= seq![opentide_semantics::truth::Truth::False]);
}

/// The text an argument writes.
spec fn said_text(of: Expr) -> Text {
    match of.says {
        Says::Text(text) => text@,
        _ => Seq::empty(),
    }
}

/// The texts written after the first argument are their own values.
proof fn lemma_worked_texts(q: Asked, args: Seq<Expr>, picks: Seq<Value>)
    requires
        texts_follow(args),
    ensures
        all_worked(q, args, picks).len() == args.len(),
        forall|i: int|
            1 <= i < args.len() ==> #[trigger] all_worked(q, args, picks)[i] == Value::Str(
                said_text(args[i]),
            ),
    decreases args.len(),
{
    if args.len() > 0 {
        let less = args.drop_last();
        let n = all_reads(less).len() as int;
        assert forall|i: int| 1 <= i < less.len() implies (#[trigger] less[i]).says is Text by {
            assert(less[i] == args[i]);
        }
        lemma_worked_texts(q, less, picks.take(n));
        lemma_all_worked_step(q, args, picks);
        let all = all_worked(q, args, picks);
        assert forall|i: int| 1 <= i < args.len() implies #[trigger] all[i] == Value::Str(said_text(args[i])) by {
            if i < less.len() {
                assert(less[i] == args[i]);
                assert(all[i] == all_worked(q, less, picks.take(n))[i]);
            } else {
                let last = args.last();
                assert(last == args[i] && last.says is Text);
                assert(literal_in(last) == Some(Written::Text(said_text(last))));
                assert(worked(q, last, picks.skip(n)) == itself(literal_in(last)->0));
            }
        }
    }
}

proof fn lemma_as_text(text: Text)
    ensures
        opentide_semantics::json::as_text(Value::Str(text)) == Some(text),
{
}

/// What a script asks of the values of a call, for picks it runs for.
spec fn held_by(
    q: Asked,
    at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
) -> spec_fn(Seq<Value>) -> bool {
    |picks: Seq<Value>|
        {
            &&& !some_argument_stops(q, args, picks, false, args.len())
            &&& script_says(q, at, name, folded, args, all_worked(q, args, picks))
        }
}

/// The fields that are optional are those read with `?`.
proof fn lemma_optional_has(read: Seq<(Text, bool)>, name: Text)
    ensures
        all_optional(Seq::empty(), read).contains(name) <==> exists|i: int|
            0 <= i < read.len() && (#[trigger] read[i]).0 == name && read[i].1,
    decreases read.len(),
{
    if read.len() > 0 {
        let less = read.drop_last();
        lemma_optional_has(less, name);
        let before = all_optional(Seq::empty(), less);
        let after = all_optional(Seq::empty(), read);
        let last = read.last();
        assert(after == with_field(before, last.0, last.1));
        if after != before {
            assert(after == before.push(last.0));
            assert(after[before.len() as int] == last.0);
            assert forall|x: Text| before.contains(x) implies #[trigger] after.contains(x) by {
                let k = choose|k: int| 0 <= k < before.len() && before[k] == x;
                assert(after[k] == x);
            }
        }
        if after.contains(name) {
            if before.contains(name) {
                let i = choose|i: int| 0 <= i < less.len() && (#[trigger] less[i]).0 == name && less[i].1;
                assert(read[i] == less[i]);
            } else {
                assert(read[read.len() - 1].0 == name && read[read.len() - 1].1);
            }
        }
        if exists|i: int| 0 <= i < read.len() && (#[trigger] read[i]).0 == name && read[i].1 {
            let i = choose|i: int| 0 <= i < read.len() && (#[trigger] read[i]).0 == name && read[i].1;
            if i < less.len() {
                assert(less[i] == read[i]);
            }
        }
    }
}

/// Every field read is optional and unmapped exactly where the optional ones are
/// all there is and no index has one.
proof fn lemma_unmapped_reads(q: Asked, read: Seq<(Text, bool)>, optional: Seq<String>)
    requires
        views(optional) == all_optional(Seq::empty(), read),
        views(optional).len() == optional.len(),
    ensures
        none_mapped(q, read) <==> !some_sure(read) && optional.len() > 0 && !any_mapped(q, optional),
{
    let all = all_optional(Seq::empty(), read);
    if none_mapped(q, read) {
        assert(!some_sure(read));
        lemma_optional_has(read, read[0].0);
        assert(all.contains(read[0].0));
        if any_mapped(q, optional) {
            let k = choose|k: int| 0 <= k < optional.len() && is_mapped(q, #[trigger] optional[k]@);
            assert(views(optional)[k] == optional[k]@);
            assert(all.contains(all[k]));
            lemma_optional_has(read, all[k]);
        }
    }
    if !some_sure(read) && optional.len() > 0 && !any_mapped(q, optional) {
        if read.len() == 0 {
            assert(all =~= Seq::<Text>::empty());
        }
        assert forall|i: int| 0 <= i < read.len() implies (#[trigger] read[i]).1 && !is_mapped(q, read[i].0) by {
            assert(read[i].1);
            lemma_optional_has(read, read[i].0);
            assert(all.contains(read[i].0));
            let k = choose|k: int| 0 <= k < all.len() && all[k] == read[i].0;
            assert(views(optional)[k] == optional[k]@);
        }
    }
}

/// A script does not run where the only fields it reads are arguments themselves
/// and none has a value.
proof fn lemma_bare_fields(q: Asked, args: Seq<Expr>, picks: Seq<Value>, from: nat)
    requires
        from >= args.len(),
        forall|i: int|
            0 <= i < args.len() ==> (#[trigger] args[i]).says is Field || !names_a_field(args[i]),
        all_reads(args).len() > 0,
        forall|j: int|
            0 <= j < all_reads(args).len() ==> !there(value_of(q, (#[trigger] all_reads(args)[j]).0)),
    ensures
        some_argument_stops(q, args, picks, false, from),
    decreases args.len(),
{
    let less = args.drop_last();
    let last = args.last();
    let n = all_reads(less).len() as int;
    assert(all_reads(args) == all_reads(less) + reads(last));
    if let Says::Field { name, optional } = last.says {
        assert(reads(last) == seq![(name@, optional)]);
        assert(all_reads(args)[n] == (name@, optional));
        assert(literal_in(last) is None);
        assert(stops(q, last, picks.skip(n), false));
    } else {
        assert(last == args[args.len() - 1]);
        lemma_no_reads(last);
        assert(all_reads(args) =~= all_reads(less));
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]).says is Field || !names_a_field(less[i]) by {
            assert(less[i] == args[i]);
        }
        lemma_bare_fields(q, less, picks.take(n), from);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::glob::written;

    #[test]
    fn a_backslash_in_a_pattern_takes_the_next_character() {
        for (pattern, as_written) in [
            (r"*y\z", "*yz"),
            (r"*y\\z\*", r"*y\\z\*"),
            (r"*y\", r"*y\\"),
            (r"a?\?", r"a?\?"),
        ] {
            assert_eq!(written(&marks(pattern)), as_written);
        }
    }
}
