//! A function or a field as a condition.

#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is};
#[cfg(verus_keep_ghost)]
use super::script::{all_optional, lemma_fields_add, lemma_no_reads, some_sure, views, went_on};
#[cfg(verus_keep_ghost)]
use super::shape::{any_mapped, lemma_names, lemma_some_names};
use super::{Cond, Lower, is_field, reads_a_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    anywhere, bare, call, is_predicate, later_named, mapped_in, none_mapped, odd_network as odd_in,
    runs_with_values, script_call as in_script, text_of_call, texts_after, texts_follow,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, boxed_name, index_holds as index_says, is_field as field_in, literal_in,
    names_a_field, reads, run_reads, some_names, type_in, wildcard_shape,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked, asked, is_mapped, read_as, value_of};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate};
use crate::glob::{Mark, like};
#[cfg(verus_keep_ghost)]
use crate::glob::{Part, is_like, parts};
use crate::index::{equal, in_networks, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, beside, is_address, is_literal, is_one, itself, own_address};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, says};
use crate::texts::address::{addressed, as_own};
#[cfg(verus_keep_ghost)]
use crate::told::{
    self, lemma_tests_tell, lemma_text_worth, one_meets, plain, tells, there, true_when, worth,
};
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::Calc;
use opentide_eql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, ends, fold, glob, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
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
spec fn says_field_call(
    q: Asked,
    node: Expr,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    first: Expr,
) -> bool {
    let odd = name == "cidrMatch"@ && odd_in(args);
    let is = asked(q, boxed_name(name, folded), node.at);
    &&& odd && texts_follow(args) || !texts_follow(args) && !later_named(args) ==> call(q, node)
        == boxed_answer(q, all_reads(args), true, is)
    &&& !odd && texts_follow(args) ==> call(q, node) == of_field(
        q,
        first,
        index_says(q, name, folded, value_of(q, field_name(first)), texts_after(args)),
    )
    &&& !odd && !texts_follow(args) && later_named(args) ==> call(q, node) == in_script(q, node)
}

/// The same, where no argument after the first names a field.
proof fn lemma_field_call_alone(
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
        !later_named(args),
    ensures
        says_field_call(q, node, name, folded, args, first),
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
}

/// The same, where a later argument names a field.
proof fn lemma_field_call_named(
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
        later_named(args),
    ensures
        says_field_call(q, node, name, folded, args, first),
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
    if texts_follow(args) {
        lemma_texts_name_nothing(args);
    }
    if optional && !is_mapped(q, field) && !mapped_in(q, node) {
        lemma_script_unanswered(q, node, args);
    }
}

/// Whether a field read is optional and no index has it.
spec fn lacks(q: Asked, field: (Text, bool)) -> bool {
    field.1 && !is_mapped(q, field.0)
}

/// What names no mapped field reads only fields that no index has.
proof fn lemma_reads_lack(q: Asked, of: Expr)
    requires
        !mapped_in(q, of),
    ensures
        forall|i: int| 0 <= i < reads(of).len() ==> lacks(q, #[trigger] reads(of)[i]),
    decreases of, 1nat, 0nat,
{
    lemma_parts_smaller(of);
    match of.says {
        Says::Field { name, optional } => {
            assert(optional && !is_mapped(q, name@));
            assert(reads(of) =~= seq![(name@, optional)]);
            assert(forall|i: int| 0 <= i < reads(of).len() ==> lacks(q, #[trigger] reads(of)[i]));
        },
        Says::Signed { of: x, .. } => {
            assert(parts_of(of)[0] == *x);
            lemma_reads_lack(q, *x);
            assert(reads(of) == reads(*x));
            assert(forall|i: int| 0 <= i < reads(of).len() ==> lacks(q, #[trigger] reads(of)[i]));
        },
        Says::Math(first, rest) => {
            assert(parts_of(of)[0] == *first);
            lemma_reads_lack(q, *first);
            assert forall|i: int| 0 <= i < rest@.len() implies is_smaller_than(
                #[trigger] rest@[i].1,
                of,
            ) && !mapped_in(q, rest@[i].1) by {
                assert(parts_of(of)[i + 1] == rest@[i].1);
            }
            lemma_run_lacks(q, of, rest@);
            let after = run_reads(rest@);
            assert forall|i: int| 0 <= i < reads(of).len() implies lacks(
                q,
                #[trigger] reads(of)[i],
            ) by {
                let n = reads(*first).len() as int;
                assert(reads(of) == reads(*first) + after);
                if i < n {
                    assert(reads(of)[i] == reads(*first)[i]);
                } else {
                    assert(reads(of)[i] == after[i - n]);
                }
            }
            assert(forall|i: int| 0 <= i < reads(of).len() ==> lacks(q, #[trigger] reads(of)[i]));
        },
        Says::Call { args, .. } => {
            assert forall|i: int| 0 <= i < args@.len() implies is_smaller_than(
                #[trigger] args@[i],
                of,
            ) && !mapped_in(q, args@[i]) by {
                assert(parts_of(of)[i] == args@[i]);
            }
            lemma_args_lack(q, of, args@);
            assert(reads(of) == all_reads(args@));
            assert(forall|i: int| 0 <= i < reads(of).len() ==> lacks(q, #[trigger] reads(of)[i]));
        },
        _ => {
            assert(forall|i: int| 0 <= i < reads(of).len() ==> lacks(q, #[trigger] reads(of)[i]));
        },
    }
}

/// The same of the operands of a run.
proof fn lemma_run_lacks(q: Asked, of: Expr, rest: Seq<(Calc, Expr)>)
    requires
        forall|i: int| 0 <= i < rest.len() ==> is_smaller_than(#[trigger] rest[i].1, of),
        forall|i: int| 0 <= i < rest.len() ==> !mapped_in(q, #[trigger] rest[i].1),
    ensures
        forall|i: int| 0 <= i < run_reads(rest).len() ==> lacks(q, #[trigger] run_reads(rest)[i]),
    decreases of, 0nat, rest.len(),
{
    if rest.len() > 0 {
        let less = rest.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies is_smaller_than(#[trigger] less[i].1, of)
            && !mapped_in(q, less[i].1) by {
            assert(less[i] == rest[i]);
        }
        lemma_run_lacks(q, of, less);
        assert(rest.last() == rest[rest.len() - 1]);
        lemma_reads_lack(q, rest.last().1);
        assert(run_reads(rest) == run_reads(less) + reads(rest.last().1));
    }
}

/// The same of some arguments.
proof fn lemma_args_lack(q: Asked, of: Expr, args: Seq<Expr>)
    requires
        forall|i: int| 0 <= i < args.len() ==> is_smaller_than(#[trigger] args[i], of),
        forall|i: int| 0 <= i < args.len() ==> !mapped_in(q, #[trigger] args[i]),
    ensures
        forall|i: int| 0 <= i < all_reads(args).len() ==> lacks(q, #[trigger] all_reads(args)[i]),
    decreases of, 0nat, args.len(),
{
    if args.len() > 0 {
        let less = args.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies is_smaller_than(#[trigger] less[i], of)
            && !mapped_in(q, less[i]) by {
            assert(less[i] == args[i]);
        }
        lemma_args_lack(q, of, less);
        assert(args.last() == args[args.len() - 1]);
        lemma_reads_lack(q, args.last());
        assert(all_reads(args) == all_reads(less) + reads(args.last()));
    }
}

/// The arguments stop where the first one does, and read what it reads.
proof fn lemma_first_stops(q: Asked, args: Seq<Expr>, picks: Seq<Value>, from: nat)
    requires
        1 <= args.len() <= from,
        forall|p: Seq<Value>| #[trigger] meaning::values::stops(q, args[0], p, false),
    ensures
        meaning::values::some_argument_stops(q, args, picks, false, from),
        all_reads(args).len() >= reads(args[0]).len(),
    decreases args.len(),
{
    let less = args.drop_last();
    let n = all_reads(less).len() as int;
    assert(all_reads(args) == all_reads(less) + reads(args.last()));
    if args.len() > 1 {
        assert(less[0] == args[0]);
        lemma_first_stops(q, less, picks.take(n), from);
    } else {
        assert(args.last() == args[0]);
        assert(meaning::values::stops(q, args[0], picks.skip(n), false));
    }
}

/// A script gives no answer where it reads no field that an index has and its
/// first argument is a field.
proof fn lemma_script_unanswered(q: Asked, node: Expr, args: Seq<Expr>)
    requires
        node.says matches Says::Call { args: x, .. } && x@ == args,
        args.len() >= 1,
        !mapped_in(q, node),
        reads(args[0]).len() > 0,
        bare(q, args[0]).says matches Says::Field { name, .. } && !there(value_of(q, name@)),
    ensures
        meaning::conditions::script_call(q, node) is None,
{
    assert forall|p: Seq<Value>| #[trigger] meaning::values::stops(q, args[0], p, false) by {
        lemma_wrapped(q, args[0], p);
    }
    lemma_first_stops(q, args, Seq::empty(), args.len());
    lemma_reads_lack(q, node);
    assert(reads(node) == all_reads(args));
    assert(none_mapped(q, all_reads(args))) by {
        assert forall|i: int| 0 <= i < all_reads(args).len() implies (#[trigger] all_reads(
            args,
        )[i]).1 && !is_mapped(q, all_reads(args)[i].0) by {
            assert(lacks(q, reads(node)[i]));
        }
    }
    lemma_names_read(args[0]);
    lemma_some_names(args);
    assert(some_names(args));
    assert forall|picks: Seq<Value>| !#[trigger] runs_with_values(q, args, picks) by {
        lemma_first_stops(q, args, picks, args.len());
    }
}

/// The meaning says so of every predicate of a field.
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
        says_field_call(q, node, name, folded, args, first),
{
    if later_named(args) {
        lemma_field_call_named(q, node, name, folded, args, first);
    } else {
        lemma_field_call_alone(q, node, name, folded, args, first);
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
    pub(super) fn bared<'e>(&self, node: &'e Expr) -> &'e Expr {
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
            r matches Way::Script(texts) ==> {
                &&& is_predicate(name@)
                &&& args@.len() >= 2
                &&& name@ != "cidrMatch"@ ==> args@.len() == 2
                &&& texts is Some <==> texts_follow(args@)
                &&& texts matches Some(all) ==> views(all@) == texts_after(args@)
            },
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
}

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
