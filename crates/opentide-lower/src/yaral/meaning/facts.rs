//! Facts of the meaning on documented cases. Each names the case of
//! `tests/cases/yaral.json` or the page that it is, and is one where a wrong
//! meaning would answer differently.
//!
//! The schema's tables are not defined here, so a fact says which types its
//! fields have.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, divide};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, column, in_order, key, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Quotient};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Argument, Call, Kind, Least, Operator, Part, Path, Sign, Within};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::*;

#[cfg(verus_keep_ghost)]
use crate::fill::{Hole, has};
#[cfg(verus_keep_ghost)]
use crate::told::filled::row_value;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{
    Asked, Defined, From, Root, Step, Typing, defined, root_message,
};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::*;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::functions::*;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::*;

verus! {

// ----- What a fact starts from -----
/// An event of a rule as it is asked: not of a group, no aggregate.
pub open spec fn rule_event(q: Asked) -> bool {
    !q.search && !q.grouped && q.totals == Map::<opentide_core::ByteSpan, Value>::empty()
}

/// A field of the variable `$e`.
pub open spec fn of_e(part: Part, path: Path) -> bool {
    part.is == Kind::Field(path) && path.of@ == seq!['e'] && path.known
}

/// A literal text with one reading.
pub open spec fn literal(part: Part, text: Seq<char>) -> bool {
    part.is matches Kind::Text(texts) && texts@.len() == 1 && texts@[0]@ == text
}

/// A comparison of two sides.
pub open spec fn compares(part: Part, a: Part, sign: Sign, b: Part, nocase: bool) -> bool {
    part.is matches Kind::Compare(x, s, y, n) && *x == a && s == sign && *y == b && n == nocase
}

/// A comparison of a field of `$e` with a literal text.
pub open spec fn field_to_text(
    part: Part,
    field: Part,
    path: Path,
    sign: Sign,
    other: Part,
    text: Seq<char>,
    nocase: bool,
) -> bool {
    compares(part, field, sign, other, nocase) && of_e(field, path) && literal(other, text)
}

/// Such a comparison is one of the two values: it reads the field and the text.
proof fn lemma_field_to_text(
    q: Asked,
    part: Part,
    field: Part,
    path: Path,
    sign: Sign,
    other: Part,
    text: Seq<char>,
    nocase: bool,
)
    requires
        rule_event(q),
        field_to_text(part, field, path, sign, other, text, nocase),
        sign == Sign::Eq || sign == Sign::Ne,
    ensures
        ({
            let case = case_of_sides(q, nocase, path_type(q, path), Typing::Unknown);
            let same = equal(field_value(q, path), Value::Str(text), case);
            holds(q, part, 0) == (if sign == Sign::Eq {
                same
            } else {
                !same
            })
        }),
{
    reveal_with_fuel(holds, 3);
    reveal_with_fuel(tested, 3);
    reveal_with_fuel(atom, 3);
    reveal_with_fuel(value_in, 3);
    reveal_with_fuel(leaf, 3);
    assert(eaches(field) =~= Seq::<Part>::empty());
    assert(eaches(other) =~= Seq::<Part>::empty());
    assert(eaches_of(part) =~= Seq::<Part>::empty());
    assert(holds(q, part, 0) == tested(q, part, 0));
    assert(tested(q, part, 0) == atom(q, part, 0, None));
    assert(value_in(q, field, 1, None) == leaf(q, field, 1, None));
    assert(value_in(q, other, 1, None) == leaf(q, other, 1, None));
    assert(leaf(q, field, 1, None) == field_value(q, path));
    assert(leaf(q, other, 1, None) == Value::Str(text));
}

// ----- Absent fields and letter case -----
/// "an absent text is empty": `$e.principal.hostname = ""` holds where the event
/// has no host name.
proof fn absent_text_is_empty(q: Asked, part: Part, field: Part, path: Path, other: Part)
    requires
        rule_event(q),
        field_to_text(part, field, path, Sign::Eq, other, Seq::empty(), false),
        field_value(q, path) == zero(q, Typing::Text),
    ensures
        holds(q, part, 0),
{
    lemma_field_to_text(q, part, field, path, Sign::Eq, other, Seq::empty(), false);
}

/// "equality keeps the case": `"web"` is not `"Web"` in a rule.
proof fn equality_keeps_the_case(q: Asked, part: Part, field: Part, path: Path, other: Part)
    requires
        rule_event(q),
        field_to_text(part, field, path, Sign::Eq, other, seq!['w', 'e', 'b'], false),
        field_value(q, path) == Value::Str(seq!['W', 'e', 'b']),
    ensures
        !holds(q, part, 0),
{
    lemma_field_to_text(q, part, field, path, Sign::Eq, other, seq!['w', 'e', 'b'], false);
    assert(seq!['W', 'e', 'b'][0] != seq!['w', 'e', 'b'][0]);
    assert(seq!['W', 'e', 'b'] != seq!['w', 'e', 'b']);
}

/// "nocase ignores the case", whichever way the vendor folds.
proof fn nocase_ignores_the_case(q: Asked, part: Part, field: Part, path: Path, other: Part)
    requires
        rule_event(q),
        field_to_text(part, field, path, Sign::Eq, other, seq!['a'], true),
        field_value(q, path) == Value::Str(seq!['A']),
        path_type(q, path) == Typing::Text,
        opentide_semantics::text::fold(folding(q), seq!['A']) == opentide_semantics::text::fold(
            folding(q),
            seq!['a'],
        ),
    ensures
        holds(q, part, 0),
{
    lemma_field_to_text(q, part, field, path, Sign::Eq, other, seq!['a'], true);
}

/// "not equal holds of an absent field".
proof fn not_equal_holds_of_absent(q: Asked, part: Part, field: Part, path: Path, other: Part)
    requires
        rule_event(q),
        field_to_text(part, field, path, Sign::Ne, other, seq!['x'], false),
        field_value(q, path) == zero(q, Typing::Text),
    ensures
        holds(q, part, 0),
{
    lemma_field_to_text(q, part, field, path, Sign::Ne, other, seq!['x'], false);
    assert(seq!['x'].len() != Seq::<char>::empty().len());
}

/// "not holds of an absent field": `not` of `= "x"` is true there too.
proof fn not_holds_of_absent(
    q: Asked,
    negated: Part,
    part: Part,
    field: Part,
    path: Path,
    other: Part,
)
    requires
        rule_event(q),
        negated.is matches Kind::Not(of) && *of == part,
        field_to_text(part, field, path, Sign::Eq, other, seq!['x'], false),
        field_value(q, path) == zero(q, Typing::Text),
    ensures
        !holds(q, part, 1) && holds(q, negated, 0),
{
    reveal_with_fuel(holds, 4);
    reveal_with_fuel(tested, 3);
    reveal_with_fuel(atom, 3);
    reveal_with_fuel(value_in, 3);
    reveal_with_fuel(leaf, 3);
    assert(eaches(field) =~= Seq::<Part>::empty());
    assert(eaches(other) =~= Seq::<Part>::empty());
    assert(eaches_of(part) =~= Seq::<Part>::empty());
    assert(value_in(q, field, 2, None) == leaf(q, field, 2, None));
    assert(value_in(q, other, 2, None) == leaf(q, other, 2, None));
    assert(seq!['x'].len() != Seq::<char>::empty().len());
    assert(!atom(q, part, 1, None));
}

/// "an absent number is zero", and so below 10.
proof fn absent_number_is_zero(q: Asked)
    ensures
        zero(q, Typing::Int) == Value::Int(0),
        ordered(zero(q, Typing::Int), Value::Int(10), Sign::Lt),
{
    lemma_two_to();
}

/// "at least, at the edge": `>=` takes the edge and `>` does not.
proof fn at_least_takes_the_edge()
    ensures
        ordered(Value::Int(10), Value::Int(10), Sign::Ge),
        !ordered(Value::Int(10), Value::Int(10), Sign::Gt),
{
}

/// A number is some units of the smallest double: more than none.
proof fn lemma_two_to()
    ensures
        0 * opentide_semantics::value::two_to(1074) < 10 * opentide_semantics::value::two_to(1074),
{
    lemma_two_to_positive(1074);
}

proof fn lemma_two_to_positive(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    reveal_with_fuel(opentide_semantics::value::two_to, 2);
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

// ----- From the event -----
/// "an absent text is empty", from the event itself: where it has no column of
/// the path's names, the field of a text type reads as the empty text.
proof fn a_field_the_event_lacks_reads_as_empty(
    q: Asked,
    path: Path,
    a: Seq<char>,
    b: Seq<char>,
    message: Seq<char>,
)
    requires
        path.of@ == seq!['e'],
        q.of.dom().contains(seq!['e']),
        q.of[seq!['e']].from is Events,
        q.of[seq!['e']].there,
        steps_of(path) == seq![Step::Name(a), Step::Name(b)],
        root_named(a) is None,
        a != "metadata"@,
        b != "seconds"@,
        a.len() > 0,
        field_typing(root_message(Root::Udm), a) == (Typing::Message(message), false),
        field_typing(message, b) == (Typing::Text, false),
        column(Value::Map(q.of[seq!['e']].event), a + seq!['.'] + b) == Value::Missing,
    ensures
        field_value(q, path) == Value::Str(Seq::empty()),
{
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    let top = start(Root::Udm);
    let inner = Typing::Message(message);
    assert(prefix(steps) is None);
    assert(rootless(steps) == steps);
    assert(root_of(of.from, steps) == Root::Udm);
    assert(own_column(of.from, steps) is None);
    assert(steps.last() == Step::Name(b));
    assert(steps.skip(1) =~= seq![Step::Name(b)]);
    assert(steps.skip(1).skip(1) =~= Seq::<Step>::empty());
    assert(!has_key(steps));
    reveal_with_fuel(typed_after, 3);
    reveal_with_fuel(in_copy, 3);
    assert(typed_after(top, steps) == Typing::Text);
    assert(dotted(Seq::empty(), a) == a);
    assert(dotted(a, b) == a + seq!['.'] + b);
    let names = Seq::<Seq<char>>::empty();
    assert(in_copy(of.copy, top, record(of), Seq::empty(), names, steps) == in_copy(
        of.copy,
        inner,
        record(of),
        a,
        names.push(a),
        steps.skip(1),
    ));
}

/// "a plain test holds if some element does": the copy that has the second
/// element of a repeated field reads it.
proof fn a_copy_reads_its_element(
    copy: Map<Seq<Seq<char>>, nat>,
    event: Value,
    name: Seq<char>,
    message: Seq<char>,
    x: Value,
    y: Value,
)
    requires
        name.len() > 0,
        field_typing(message, name) == (Typing::Text, true),
        column(event, name) == Value::List(seq![x, y]),
        copy.dom().contains(seq![name]),
        copy[seq![name]] == 1,
    ensures
        in_copy(
            copy,
            Typing::Message(message),
            event,
            Seq::empty(),
            Seq::empty(),
            seq![Step::Name(name)],
        ) == y,
{
    let steps = seq![Step::Name(name)];
    assert(steps.skip(1) =~= Seq::<Step>::empty());
    assert(Seq::<Seq<char>>::empty().push(name) =~= seq![name]);
    reveal_with_fuel(in_copy, 2);
}

// ----- Enums -----
/// "`nocase` ignores case in a string or regular expression comparison and not
/// in an enum comparison" (profile, "letter case").
proof fn nocase_does_not_fold_an_enum(q: Asked, names: Seq<Seq<char>>)
    requires
        !q.search,
    ensures
        case_of_sides(q, true, Typing::Enum(names), Typing::Unknown) == Case::Exact,
        !equal(
            Value::Str(seq!['A']),
            Value::Str(seq!['a']),
            case_of_sides(q, true, Typing::Enum(names), Typing::Unknown),
        ),
{
    assert(seq!['A'][0] != seq!['a'][0]);
    assert(seq!['A'] != seq!['a']);
}

/// An absent enum reads as the value its list names as none (profile,
/// "missing").
proof fn absent_enum_is_its_unspecified_value(q: Asked, names: Seq<Seq<char>>)
    requires
        names.len() > 0,
        unspecified(names[0]),
    ensures
        zero(q, Typing::Enum(names)) == Value::Str(names[0]),
{
}

/// "An entity's type is the one enum whose page lists no such value: an absent
/// one stays missing, which is none of the listed values" (profile, "missing"):
/// `!= "ASSET"` holds of it.
proof fn absent_entity_type_is_none_of_them(q: Asked, names: Seq<Seq<char>>, asset: Seq<char>)
    requires
        names.len() > 0,
        !unspecified(names[0]),
    ensures
        zero(q, Typing::Enum(names)) == Value::Missing,
        !equal(zero(q, Typing::Enum(names)), Value::Str(asset), Case::Exact),
{
}

/// "enum order" is a box: no order of names is given.
proof fn enum_order_is_a_box(q: Asked, part: Part, a: Part, b: Part, path: Path)
    requires
        rule_event(q),
        compares(part, a, Sign::Lt, b, false),
        of_e(a, path),
        path_type(q, path) is Enum,
        literal(b, seq!['A']),
    ensures
        holds(q, part, 0) == (one(boxed_as(q, "yaral.enum_order"@, part)) == Value::Bool(true)),
{
    reveal_with_fuel(holds, 3);
    reveal_with_fuel(tested, 3);
    reveal_with_fuel(atom, 3);
    reveal_with_fuel(value_in, 3);
    reveal_with_fuel(leaf, 3);
    assert(eaches(a) =~= Seq::<Part>::empty());
    assert(eaches(b) =~= Seq::<Part>::empty());
    assert(eaches_of(part) =~= Seq::<Part>::empty());
    assert(holds(q, part, 0) == atom(q, part, 0, None));
}

// ----- Repeated fields -----
/// "an element out of bounds is empty": a list of one has no seventh element.
proof fn element_out_of_bounds_is_empty(q: Asked)
    ensures
        item(seq![Value::Str(seq!['a'])], 6) == Value::Missing,
        or_zero(q, Typing::Text, item(seq![Value::Str(seq!['a'])], 6)) == Value::Str(Seq::empty()),
{
}

/// "an element by its place": `[1]` is the second.
proof fn element_one_is_the_second()
    ensures
        item(seq![Value::Str(seq!['a']), Value::Str(seq!['b'])], 1) == Value::Str(seq!['b']),
{
}

/// `any` over a list of two: the second element counts ("any looks for one
/// element").
proof fn any_looks_at_the_second(q: Asked, part: Part, each: Part, field: Part, path: Path, b: Part)
    requires
        rule_event(q),
        compares(part, each, Sign::Eq, b, false),
        each.is matches Kind::Each(every, of) && !every && *of == field,
        of_e(field, path),
        literal(b, seq!['b']),
        path_type(q, path) == Typing::Text,
        !nested(q, path),
        each_list(q, path) == seq![Value::Str(seq!['a']), Value::Str(seq!['b'])],
    ensures
        holds(q, part, 0),
{
    lemma_each(q, part, each, field, path, b, seq!['b'], false, Sign::Eq);
    let list = each_list(q, path);
    let second = Some(list[1]);
    assert(atom(q, part, 0, second));
}

/// "all looks at every element", and "not all is not the negated test": of
/// `["a", "b"]`, not all are `"a"`, and it is not so that all differ from it.
proof fn not_all_is_not_all_differ(
    q: Asked,
    part: Part,
    differ: Part,
    each: Part,
    field: Part,
    path: Path,
    a: Part,
)
    requires
        rule_event(q),
        compares(part, each, Sign::Eq, a, false),
        compares(differ, each, Sign::Ne, a, false),
        each.is matches Kind::Each(every, of) && every && *of == field,
        of_e(field, path),
        literal(a, seq!['a']),
        path_type(q, path) == Typing::Text,
        !nested(q, path),
        each_list(q, path) == seq![Value::Str(seq!['a']), Value::Str(seq!['b'])],
    ensures
        !holds(q, part, 0),
        !holds(q, differ, 0),
{
    lemma_each(q, part, each, field, path, a, seq!['a'], true, Sign::Eq);
    lemma_each(q, differ, each, field, path, a, seq!['a'], true, Sign::Ne);
    assert(seq!['a'][0] != seq!['b'][0]);
    assert(seq!['a'] != seq!['b']);
    let list = each_list(q, path);
    let first = Some(list[0]);
    let last = Some(list[1]);
    assert(!atom(q, part, 0, last));
    assert(!atom(q, differ, 0, first));
}

/// A test with `any` or `all` of a path beside a literal text.
proof fn lemma_each(
    q: Asked,
    part: Part,
    each: Part,
    field: Part,
    path: Path,
    other: Part,
    text: Seq<char>,
    every: bool,
    sign: Sign,
)
    requires
        rule_event(q),
        each.is matches Kind::Each(all, of) && all == every && *of == field,
        of_e(field, path),
        literal(other, text),
        path_type(q, path) == Typing::Text,
        !nested(q, path),
        compares(part, each, sign, other, false),
        sign == Sign::Eq || sign == Sign::Ne,
    ensures
        holds(q, part, 0) == (if every {
            forall|i: int|
                0 <= i < each_list(q, path).len() ==> atom(
                    q,
                    part,
                    0,
                    Some(#[trigger] each_list(q, path)[i]),
                )
        } else {
            exists|i: int|
                0 <= i < each_list(q, path).len() && atom(
                    q,
                    part,
                    0,
                    Some(#[trigger] each_list(q, path)[i]),
                )
        }),
        forall|element: Value| #[trigger]
            atom(q, part, 0, Some(element)) == (if sign == Sign::Eq {
                equal(element, Value::Str(text), Case::Exact)
            } else {
                !equal(element, Value::Str(text), Case::Exact)
            }),
{
    reveal_with_fuel(holds, 3);
    reveal_with_fuel(tested, 3);
    reveal_with_fuel(atom, 3);
    reveal_with_fuel(value_in, 3);
    reveal_with_fuel(leaf, 3);
    reveal_with_fuel(eaches, 2);
    assert(eaches(each) =~= seq![each]);
    assert(eaches(other) =~= Seq::<Part>::empty());
    assert(eaches_of(part) =~= seq![each]);
    assert(holds(q, part, 0) == tested(q, part, 0));
    assert forall|element: Value| #[trigger]
        atom(q, part, 0, Some(element)) == (if sign == Sign::Eq {
            equal(element, Value::Str(text), Case::Exact)
        } else {
            !equal(element, Value::Str(text), Case::Exact)
        }) by {
        assert(value_in(q, each, 1, Some(element)) == leaf(q, each, 1, Some(element)));
        assert(value_in(q, other, 1, Some(element)) == leaf(q, other, 1, Some(element)));
    }
}

/// "No page says what `any` and `all` give on a repeated field with no element"
/// (profile, open `empty_list`): where the list is empty, `any` is false and
/// `all` true.
proof fn an_empty_list_has_no_any_and_every_all(
    q: Asked,
    some: Part,
    every: Part,
    each_some: Part,
    each_every: Part,
    field: Part,
    path: Path,
    other: Part,
)
    requires
        rule_event(q),
        compares(some, each_some, Sign::Eq, other, false),
        compares(every, each_every, Sign::Eq, other, false),
        each_some.is matches Kind::Each(all, of) && !all && *of == field,
        each_every.is matches Kind::Each(all, of) && all && *of == field,
        of_e(field, path),
        literal(other, Seq::empty()),
        path_type(q, path) == Typing::Text,
        !nested(q, path),
        whole(q, path).len() == 0,
        !crate::told::second(q.env, "yaral:empty_list"@),
    ensures
        !holds(q, some, 0),
        holds(q, every, 0),
{
    lemma_each(q, some, each_some, field, path, other, Seq::empty(), false, Sign::Eq);
    lemma_each(q, every, each_every, field, path, other, Seq::empty(), true, Sign::Eq);
}

/// The other answer of `empty_list`: the list is one empty text, which `any`
/// finds.
proof fn an_empty_list_may_be_one_empty_text(
    q: Asked,
    some: Part,
    each: Part,
    field: Part,
    path: Path,
    other: Part,
)
    requires
        rule_event(q),
        compares(some, each, Sign::Eq, other, false),
        each.is matches Kind::Each(all, of) && !all && *of == field,
        of_e(field, path),
        literal(other, Seq::empty()),
        path_type(q, path) == Typing::Text,
        !nested(q, path),
        whole(q, path).len() == 0,
        crate::told::second(q.env, "yaral:empty_list"@),
    ensures
        holds(q, some, 0),
{
    lemma_each(q, some, each, field, path, other, Seq::empty(), false, Sign::Eq);
    let list = each_list(q, path);
    assert(list =~= seq![Value::Str(Seq::empty())]);
    let only = Some(list[0]);
    assert(atom(q, some, 0, only));
}

/// "a key with two values gives the first" (repeated fields, map access).
proof fn a_key_given_twice_gives_the_first(
    first: Value,
    second: Value,
    name: Seq<char>,
    one_value: Value,
)
    requires
        column(first, "key"@) == Value::Str(name),
        column(first, "value"@) == one_value,
        column(second, "key"@) == Value::Str(name),
    ensures
        keyed(Value::List(seq![first, second]), name) == one_value,
{
    reveal_with_fuel(labelled, 2);
}

/// "an absent key is empty": no entry has it.
proof fn an_absent_key_is_empty(q: Asked, name: Seq<char>)
    ensures
        keyed(Value::List(Seq::empty()), name) == Value::Missing,
        or_zero(q, Typing::Text, keyed(Value::List(Seq::empty()), name)) == Value::Str(
            Seq::empty(),
        ),
{
    reveal_with_fuel(labelled, 1);
}

// ----- Variables, `n of`, arithmetic -----
/// "`$var` // equivalent to `#var > 0`" (condition syntax): counted none is
/// false.
proof fn a_variable_counted_none_is_false(q: Asked, name: Seq<char>)
    requires
        q.counts.dom().contains(name),
        q.counts[name] == Value::Int(0),
    ensures
        !exists_named(q, name),
{
}

/// "`0 of` is always true, more than there are parts never" (profile).
proof fn none_of_is_true_and_three_of_two_is_false()
    ensures
        enough(Least::Number(0), 0, 2),
        !enough(Least::Number(3), 2, 2),
        !enough(Least::Any, 0, 2),
        !enough(Least::All, 1, 2),
{
}

/// A division of whole numbers is one of real numbers: 7 by 2 is no whole
/// number (the case of a sum divided by 2, which is 3.5).
proof fn division_is_real()
    ensures
        !(applied(Operator::Divide, Value::Int(7), Value::Int(2)) is Int),
{
}

/// A chain is read from the left: `a - b - c`.
proof fn a_chain_is_read_from_the_left(a: Value, b: Value, c: Value)
    ensures
        calculated(a, seq![(Operator::Subtract, b), (Operator::Subtract, c)]) == arithmetic(
            Operation::Subtract,
            arithmetic(Operation::Subtract, a, b),
            c,
        ),
{
    reveal_with_fuel(calculated, 3);
    let rest = seq![(Operator::Subtract, b), (Operator::Subtract, c)];
    assert(rest.drop_last() =~= seq![(Operator::Subtract, b)]);
    assert(rest.drop_last().drop_last() =~= Seq::<(Operator, Value)>::empty());
}

/// "No page says whether the backslash of these is a part of the text"
/// (profile, open `string_escape`): each answer is one of the two texts.
proof fn an_unknown_escape_has_two_readings(q: Asked, part: Part)
    requires
        part.is matches Kind::Text(texts) && texts@.len() == 2,
    ensures
        part.is matches Kind::Text(texts) && leaf(q, part, 1, None) == Value::Str(
            if crate::told::second(q.env, "yaral:string_escape"@) {
                texts@[1]@
            } else {
                texts@[0]@
            },
        ),
{
}

// ----- Regular expressions, `in`, connectives and calls -----
/// "a regex matches a part and keeps the case", and "a negated regex holds of an
/// absent field": `=` is whether the pattern is found, and `!=` is `not =`. A pattern
/// that starts with `(?i)` does not keep the case.
proof fn a_regex_and_its_negation(
    q: Asked,
    part: Part,
    differ: Part,
    field: Part,
    path: Path,
    other: Part,
)
    requires
        rule_event(q),
        compares(part, field, Sign::Eq, other, false),
        compares(differ, field, Sign::Ne, other, false),
        of_e(field, path),
        other.is matches Kind::Regex(pattern) && !"(?i)"@.is_prefix_of(pattern@),
        path_type(q, path) == Typing::Text,
    ensures
        other.is matches Kind::Regex(pattern) && holds(q, part, 0) == found_in(
            pattern@,
            field_value(q, path),
            Case::Exact,
        ),
        holds(q, differ, 0) == !holds(q, part, 0),
{
    reveal_with_fuel(holds, 3);
    reveal_with_fuel(tested, 3);
    reveal_with_fuel(atom, 3);
    reveal_with_fuel(value_in, 3);
    reveal_with_fuel(leaf, 3);
    assert(eaches(field) =~= Seq::<Part>::empty());
    assert(eaches(other) =~= Seq::<Part>::empty());
    assert(eaches_of(part) =~= Seq::<Part>::empty());
    assert(eaches_of(differ) =~= Seq::<Part>::empty());
    assert(holds(q, part, 0) == atom(q, part, 0, None));
    assert(holds(q, differ, 0) == atom(q, differ, 0, None));
    assert(value_in(q, field, 1, None) == leaf(q, field, 1, None));
    assert(value_in(q, other, 1, None) == leaf(q, other, 1, None));
}

/// A field of `$e` beside `in`: it holds where a value of the list is met.
proof fn lemma_in(q: Asked, part: Part, field: Part, path: Path, within: Within, list: Part)
    requires
        rule_event(q),
        part.is matches Kind::In(a, w, b, nocase) && *a == field && w == within && *b == list
            && !nocase,
        of_e(field, path),
        path_type(q, path) == Typing::Text,
        list.is is List,
    ensures
        found_among(q, within, one(field_value(q, path)), list.is, Case::Exact) matches Some(found)
            && holds(q, part, 0) == found,
{
    reveal_with_fuel(holds, 3);
    reveal_with_fuel(tested, 3);
    reveal_with_fuel(atom, 3);
    reveal_with_fuel(value_in, 3);
    reveal_with_fuel(leaf, 3);
    assert(eaches(field) =~= Seq::<Part>::empty());
    assert(eaches_of(part) =~= Seq::<Part>::empty());
    assert(holds(q, part, 0) == atom(q, part, 0, None));
    assert(value_in(q, field, 1, None) == leaf(q, field, 1, None));
}

/// "in a list, with the case", "in a list of patterns" and "in a list of
/// networks": each compares with the `value` of a row of the list.
proof fn in_a_list_by_its_kind(
    q: Asked,
    plain: Part,
    pattern: Part,
    network: Part,
    field: Part,
    path: Path,
    list: Part,
    text: Seq<char>,
)
    requires
        rule_event(q),
        plain.is matches Kind::In(a, w, b, n) && *a == field && w == Within::Plain && *b == list
            && !n,
        pattern.is matches Kind::In(a, w, b, n) && *a == field && w == Within::Regex && *b == list
            && !n,
        network.is matches Kind::In(a, w, b, n) && *a == field && w == Within::Cidr && *b == list
            && !n,
        of_e(field, path),
        path_type(q, path) == Typing::Text,
        field_value(q, path) == Value::Str(text),
        list.is matches Kind::List(name) && (q.env.references)(name@).len() == 1,
    ensures
        list.is matches Kind::List(name) && {
            let row = cell((q.env.references)(name@)[0], "value"@);
            &&& row == Value::Str(text) ==> holds(q, plain, 0)
            &&& holds(q, pattern, 0) == (row matches Value::Str(of) && found_in(
                of,
                Value::Str(text),
                Case::Exact,
            ))
            &&& holds(q, network, 0) == (in_network(Value::Str(text), row) == Truth::True)
        },
{
    lemma_in(q, plain, field, path, Within::Plain, list);
    lemma_in(q, pattern, field, path, Within::Regex, list);
    lemma_in(q, network, field, path, Within::Cidr, list);
    if let Kind::List(name) = list.is {
        let first = (q.env.references)(name@)[0];
        lemma_one_is_settled(column(Value::Map(stored(first)), "value"@));
        assert(cell(first, "value"@) == one(cell(first, "value"@)));
    }
}

/// "not in a list holds of an absent field": its empty text is no other text.
proof fn an_absent_field_is_not_in_a_list(q: Asked, part: Part, field: Part, path: Path, list: Part)
    requires
        rule_event(q),
        part.is matches Kind::In(a, w, b, n) && *a == field && w == Within::Plain && *b == list
            && !n,
        of_e(field, path),
        path_type(q, path) == Typing::Text,
        field_value(q, path) == zero(q, Typing::Text),
        list.is matches Kind::List(name) && (q.env.references)(name@).len() == 1 && cell(
            (q.env.references)(name@)[0],
            "value"@,
        ) == Value::Str(seq!['a']),
    ensures
        !holds(q, part, 0),
{
    lemma_in(q, part, field, path, Within::Plain, list);
    assert(seq!['a'].len() != Seq::<char>::empty().len());
}

/// "or inside one line, and between lines": `and` takes every part, `or` one.
proof fn and_takes_all_and_or_takes_one(q: Asked, both: Part, either: Part, a: Part, b: Part)
    requires
        both.is matches Kind::And(parts) && parts@ == seq![a, b],
        either.is matches Kind::Or(parts) && parts@ == seq![a, b],
        holds(q, a, 1),
        !holds(q, b, 1),
    ensures
        !holds(q, both, 0),
        holds(q, either, 0),
{
    reveal_with_fuel(holds, 2);
    if let Kind::And(parts) = both.is {
        assert(parts@[1] == b);
    }
    if let Kind::Or(parts) = either.is {
        assert(parts@[0] == a);
    }
}

/// Two of these three answers are yes.
proof fn two_are_yes(answers: Seq<bool>)
    requires
        answers == seq![true, false, true],
    ensures
        tally(answers) == 2,
{
    reveal_with_fuel(tally, 4);
    assert(answers.drop_last() =~= seq![true, false]);
    assert(answers.drop_last().drop_last() =~= seq![true]);
    assert(answers.drop_last().drop_last().drop_last() =~= Seq::<bool>::empty());
}

/// `2 of` three tests holds where two of them do ("N of", condition syntax).
#[verifier::spinoff_prover]
proof fn two_of_three(q: Asked, part: Part, a: Part, b: Part, c: Part)
    requires
        part.is matches Kind::Of(least, parts) && least == Least::Number(2) && parts@ == seq![
            a,
            b,
            c,
        ],
        holds(q, a, 1),
        !holds(q, b, 1),
        holds(q, c, 1),
    ensures
        holds(q, part, 0),
{
    reveal_with_fuel(holds, 1);
    reveal_with_fuel(each_of, 2);
    if let Kind::Of(least, parts) = part.is {
        let answers = each_of(q, parts@, 1);
        assert(answers.len() == 3);
        assert(answers[0] && !answers[1] && answers[2]);
        assert(answers =~= seq![true, false, true]);
        two_are_yes(answers);
        assert(holds(q, part, 0) == enough(least, tally(answers), parts@.len()));
    }
}

/// A function whose row is an expression is that expression of its arguments.
proof fn a_row_is_the_function(
    q: Asked,
    call: Call,
    args: Seq<Value>,
    unknown: Value,
    row: formal::Json,
)
    requires
        call.name@ == "math.abs"@,
        !call.nocase,
        !has_metric_argument(call),
        defined(call.name@) == Some(Defined::Value(row)),
        takes(row, args.len()),
    ensures
        call_value(q, call, args, unknown) == row_value(q.env, q.own, q.now, row, args),
{
    reveal_strlit("math.abs");
    reveal_strlit("re.regex");
    assert("math.abs"@[0] != "re.regex"@[0]);
}

/// A call with an argument more than its function has is not that function.
proof fn an_argument_more_is_no_call_of_it(
    q: Asked,
    call: Call,
    args: Seq<Value>,
    unknown: Value,
    row: formal::Json,
)
    requires
        call.name@ == "math.abs"@,
        !call.nocase,
        !has_metric_argument(call),
        defined(call.name@) == Some(Defined::Value(row)),
        args.len() == 2,
        forall|hole: Hole| #[trigger] has(row, hole) ==> hole == Hole::Term(0),
    ensures
        call_value(q, call, args, unknown) == unknown,
{
    reveal_strlit("math.abs");
    reveal_strlit("re.regex");
    assert("math.abs"@[0] != "re.regex"@[0]);
}

/// "arrays length of a list": it counts the elements.
proof fn arrays_length_counts(q: Asked, call: Call, x: Value, y: Value, unknown: Value)
    requires
        call.name@ == "arrays.length"@,
        !call.nocase,
        !has_metric_argument(call),
        defined(call.name@) == Some(Defined::Here),
    ensures
        call_value(q, call, seq![Value::List(seq![x, y])], unknown) == Value::Int(2),
{
    reveal_strlit("arrays.length");
    reveal_strlit("re.regex");
    reveal_strlit("re.capture");
    reveal_strlit("re.capture_all");
    reveal_strlit("re.replace");
    reveal_strlit("group");
    lemma_arrays_length_has_no_setting(call);
}

/// `arrays.length` takes no setting.
proof fn lemma_arrays_length_has_no_setting(call: Call)
    requires
        call.name@ == "arrays.length"@,
    ensures
        settings_written(call),
{
    reveal_strlit("arrays.length");
    reveal_strlit("re.replace");
    reveal_strlit("timestamp.get_timestamp");
    reveal_strlit("re.capture");
    reveal_strlit("re.capture_all");
    reveal_strlit("strings.trim");
    reveal_strlit("strings.ltrim");
    reveal_strlit("strings.rtrim");
    reveal_strlit("strings.split");
    reveal_strlit("arrays.min");
    reveal_strlit("math.round");
    reveal_strlit("timestamp.as_unix_seconds");
    reveal_strlit("timestamp.get_");
    assert(!"timestamp.get_"@.is_prefix_of(call.name@)) by {
        assert(call.name@[0] != "timestamp.get_"@[0]);
    }
}

/// `#e` alone holds where the count is over 0 ("such as #e", getting started).
proof fn a_count_alone_is_existence(q: Asked, part: Part, many: int)
    requires
        part.is matches Kind::Count(name) && q.counts.dom().contains(name@) && q.counts[name@]
            == Value::Int(many),
    ensures
        holds(q, part, 0) == (many > 0),
{
}

/// `re.capture_all` gives the group of each match: of `a=1` with `a=(.)`, the
/// page's `1`, not the whole match. It asks for the matches with their groups.
proof fn capture_all_gives_the_group(value: Value, pattern: Seq<char>, found: Match, unknown: Value)
    requires
        matches_of(pattern, value, Asks::Groups) == Some(seq![found]),
        found.groups == seq![Some(seq!['a', '=', '1']), Some(seq!['1'])],
        !many_groups(pattern, Asks::Groups),
    ensures
        capture(value, pattern, true, unknown) == Value::List(seq![Value::Str(seq!['1'])]),
{
    let all = seq![found];
    let texts = Seq::new(all.len(), |i: int| Value::Str(captured_text(all[i])));
    assert(texts =~= seq![Value::Str(seq!['1'])]);
}

/// Two `group` calls that gather the same fields are at one element; calls of
/// another number of fields are at their own.
proof fn a_group_is_known_by_its_fields(a: Call, b: Call)
    ensures
        a.args@ == b.args@ ==> group_key(a) == group_key(b),
        a.args@.len() != b.args@.len() ==> group_key(a) != group_key(b),
{
    assert(group_key(a).len() == 1 + a.args@.len());
    assert(group_key(b).len() == 1 + b.args@.len());
    if a.args@ == b.args@ {
        assert(group_key(a) =~= group_key(b));
    }
}

// ----- Search, grouped fields, functions, limits -----
/// "Search ignores case by default, and a setting of the screen changes it"
/// (profile). A search that ignores case folds all of Unicode, whatever
/// `case_folding` picks; a written `nocase` wins and folds as `case_folding`
/// says; a rule keeps the case.
proof fn a_search_folds_all_of_unicode(q: Asked)
    ensures
        !q.search ==> case_of_sides(q, false, Typing::Text, Typing::Text) == Case::Exact,
        q.search && crate::told::second(q.env, "yaral:search_case"@) ==> case_of_sides(
            q,
            false,
            Typing::Text,
            Typing::Text,
        ) == Case::Simple,
        case_of_sides(q, true, Typing::Text, Typing::Text) == folding(q),
{
}

/// A grouped field holds where one value of one of its fields does (search
/// syntax reference, "Search grouped fields").
proof fn one_field_of_a_group_is_enough(q: Asked, names: Seq<Seq<char>>, found: Value)
    requires
        names.len() > 1,
        grouped_list(q, names[1]) == seq![found],
        equal(found, found, Case::Exact),
    ensures
        grouped_holds(q, names, found, false, Case::Exact),
{
    assert(grouped_list(q, names[1])[0] == found);
}

/// "coalesce takes the first text that is not empty".
proof fn coalesce_passes_the_empty_text()
    ensures
        coalesce(seq![Value::Str(Seq::empty()), Value::Str(seq!['b'])]) == Value::Str(seq!['b']),
{
    reveal_with_fuel(coalesce, 3);
    let args = seq![Value::Str(Seq::empty()), Value::Str(seq!['b'])];
    assert(args.skip(1) =~= seq![Value::Str(seq!['b'])]);
}

/// "You can use backslash-escaped digits (\1 to \9)" (functions, re.replace):
/// `\1` is the first group.
proof fn a_backslash_digit_is_a_group()
    ensures
        template(seq!['\\', '1']) == seq!['$', '1'],
{
    reveal_with_fuel(template, 2);
    assert(seq!['\\', '1'].skip(2) =~= Seq::<char>::empty());
    assert(seq!['$', '1'] + Seq::<char>::empty() =~= seq!['$', '1']);
}

/// Ten parts deep is past a limit of ours: the box answers.
proof fn too_deep_is_a_box(q: Asked, part: Part)
    ensures
        holds(q, part, depth_limit()) == box_holds(q, part),
{
}

// ----- What a box is told -----
/// The flattening of one list of values is that list.
proof fn lemma_flatten_one(of: Seq<Seq<Value>>)
    requires
        of.len() == 1,
    ensures
        of.flatten() == of[0],
{
    reveal_with_fuel(Seq::flatten, 2);
    assert(of.drop_first() =~= Seq::<Seq<Value>>::empty());
    assert(of[0] + Seq::<Value>::empty() =~= of[0]);
}

/// A path of `$e` of two names, `a.b`, where `a` is a message that is not
/// repeated and names no source: the event of `$e` is one of UDM events, there.
pub open spec fn two_names(q: Asked, path: Path, a: Seq<char>, b: Seq<char>) -> bool {
    &&& path.of@ == seq!['e']
    &&& q.of.dom().contains(seq!['e'])
    &&& q.of[seq!['e']].from is Events
    &&& q.of[seq!['e']].there
    &&& steps_of(path) == seq![Step::Name(a), Step::Name(b)]
    &&& root_named(a) is None
    &&& a.len() > 0
}

/// "`event_original` satisfies `any $e.principal.ip = \"192.0.2.1\"`", where
/// "ip is a repeated field" of `principal` (repeated fields): the path's
/// outermost list is the field's own, as the event has it.
proof fn lemma_one_level(q: Asked, path: Path, a: Seq<char>, b: Seq<char>, message: Seq<char>)
    requires
        two_names(q, path, a, b),
        field_typing(root_message(Root::Udm), a) == (Typing::Message(message), false),
        field_typing(message, b) == (Typing::Text, true),
    ensures
        outer_list(q, path) == column(Value::Map(q.of[seq!['e']].event), a + seq!['.'] + b),
        is_list(q, path),
        !nested(q, path),
{
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    assert(prefix(steps) is None);
    assert(rootless(steps) == steps);
    assert(root_of(of.from, steps) == Root::Udm);
    assert(steps.skip(1) =~= seq![Step::Name(b)]);
    assert(steps.skip(1).skip(1) =~= Seq::<Step>::empty());
    assert(dotted(Seq::empty(), a) == a);
    assert(dotted(a, b) == a + seq!['.'] + b);
    reveal_with_fuel(outer_at, 3);
    reveal_with_fuel(repeats, 3);
    reveal_with_fuel(levels, 3);
}

/// "`any` and `all` ... operate on the list in `event_original`" and "the
/// element list is the same for each event copy" (repeated fields): a box of
/// `any $e.principal.ip = "192.0.2.1"` is told the list, and two copies of one
/// event are told alike, whichever element each has.
proof fn any_in_a_box_is_told_the_list_of_the_event(
    q: Asked,
    other: Asked,
    part: Part,
    each: Part,
    field: Part,
    path: Path,
    lit: Part,
    a: Seq<char>,
    b: Seq<char>,
    message: Seq<char>,
)
    requires
        rule_event(q),
        rule_event(other),
        compares(part, each, Sign::Eq, lit, false),
        each.is matches Kind::Each(every, of) && !every && *of == field,
        of_e(field, path),
        literal(lit, seq!['x']),
        two_names(q, path, a, b),
        two_names(other, path, a, b),
        field_typing(root_message(Root::Udm), a) == (Typing::Message(message), false),
        field_typing(message, b) == (Typing::Text, true),
        other.of[seq!['e']].event == q.of[seq!['e']].event,
    ensures
        told(q, part) == seq![column(Value::Map(q.of[seq!['e']].event), a + seq!['.'] + b)],
        told(other, part) == told(q, part),
{
    lemma_one_level(q, path, a, b, message);
    lemma_one_level(other, path, a, b, message);
    reveal_with_fuel(told, 2);
    assert(told(q, lit) =~= Seq::<Value>::empty());
    assert(told(other, lit) =~= Seq::<Value>::empty());
    assert(told(q, each) == seq![outer_list(q, path)]);
    assert(told(other, each) == seq![outer_list(other, path)]);
    assert(seq![outer_list(q, path)] + Seq::<Value>::empty() =~= seq![outer_list(q, path)]);
    assert(seq![outer_list(other, path)] + Seq::<Value>::empty() =~= seq![outer_list(other, path)]);
}

/// "Returns the number of repeated field elements" (functions, arrays.length):
/// a box of `arrays.length($e.principal.ip)` is told the list of the event, not
/// the element of the copy.
proof fn a_list_argument_is_told_its_list(
    q: Asked,
    part: Part,
    call: Call,
    field: Part,
    path: Path,
    a: Seq<char>,
    b: Seq<char>,
    message: Seq<char>,
)
    requires
        rule_event(q),
        part.is == Kind::Call(call),
        call.name@ == "arrays.length"@,
        call.args@.len() == 1,
        call.args@[0].value == Some(field),
        of_e(field, path),
        two_names(q, path, a, b),
        field_typing(root_message(Root::Udm), a) == (Typing::Message(message), false),
        field_typing(message, b) == (Typing::Text, true),
    ensures
        told(q, part) == seq![column(Value::Map(q.of[seq!['e']].event), a + seq!['.'] + b)],
{
    reveal_strlit("arrays.length");
    reveal_strlit("arrays.");
    reveal_strlit("group");
    assert("arrays.length"@[0] != "group"@[0]);
    assert("arrays."@.is_prefix_of(call.name@)) by {
        assert(call.name@.subrange(0, 7) =~= "arrays."@);
    }
    lemma_one_level(q, path, a, b, message);
    assert(call.name@ != "group"@);
    let all = told_arguments(q, call);
    assert(all[0] == told_argument(q, call, field));
    assert(told_argument(q, call, field) == seq![outer_list(q, path)]);
    lemma_flatten_one(all);
    assert(told(q, part) == all.flatten());
}

/// "Column-based: Value must exist ANYWHERE in the column" (data tables):
/// `$e.principal.hostname in %t.c` is told the field alone, whichever row of
/// the table is looked at; `%t.c in %list` is told the column's value in the
/// row that is looked at ("Row-based ... All conditions must match within the
/// SAME row").
proof fn in_a_column_is_told_the_value_and_not_the_column(
    q: Asked,
    within: Part,
    field: Part,
    path: Path,
    column_part: Part,
    of_column: Part,
    list: Part,
)
    requires
        rule_event(q),
        within.is matches Kind::In(x, w, y, n) && *x == field && w == Within::Plain && *y
            == column_part && !n,
        of_e(field, path),
        column_part.is is Column,
        of_column.is matches Kind::In(x, w, y, n) && *x == column_part && w == Within::Plain && *y
            == list && !n,
        list.is is List,
    ensures
        told(q, within) == told_field(q, path),
        told(q, within) == seq![field_value(q, path)],
        column_part.is matches Kind::Column(t, c) && told(q, of_column) == seq![
            column_value(q, t@, c@),
        ],
{
    reveal_with_fuel(told, 2);
}

/// "`any` and `all` ... operate on the list in `event_original`" (repeated
/// fields), and no page says which list that is for `$e.about.ip`, where
/// `about` is "a repeated message field" and "ip is a repeated string field":
/// each `ip` of each `about`, or the zero value for the `about` that has none,
/// as the page's copies of `event_repeated_message` show. So `any $e.about.ip =
/// "192.0.2.1"` is the module's box, told the list of `about` with all it holds.
proof fn any_through_two_repeated_fields_is_a_box(
    q: Asked,
    part: Part,
    each: Part,
    field: Part,
    path: Path,
    lit: Part,
    a: Seq<char>,
    b: Seq<char>,
    message: Seq<char>,
)
    requires
        rule_event(q),
        compares(part, each, Sign::Eq, lit, false),
        each.is matches Kind::Each(every, of) && !every && *of == field,
        of_e(field, path),
        literal(lit, seq!['x']),
        two_names(q, path, a, b),
        field_typing(root_message(Root::Udm), a) == (Typing::Message(message), true),
        field_typing(message, b) == (Typing::Text, true),
    ensures
        nested(q, path),
        holds(q, part, 0) == box_holds(q, part),
        told(q, part) == seq![column(Value::Map(q.of[seq!['e']].event), a)],
{
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    assert(prefix(steps) is None);
    assert(rootless(steps) == steps);
    assert(root_of(of.from, steps) == Root::Udm);
    assert(steps.skip(1) =~= seq![Step::Name(b)]);
    assert(steps.skip(1).skip(1) =~= Seq::<Step>::empty());
    assert(dotted(Seq::empty(), a) == a);
    reveal_with_fuel(levels, 3);
    reveal_with_fuel(outer_at, 2);
    assert(outer_list(q, path) == column(Value::Map(q.of[seq!['e']].event), a));
    reveal_with_fuel(holds, 2);
    reveal_with_fuel(eaches, 2);
    assert(eaches(each) =~= seq![each]);
    assert(eaches(lit) =~= Seq::<Part>::empty());
    assert(eaches_of(part) =~= seq![each]);
    assert(holds(q, part, 0) == tested(q, part, 0));
    reveal_with_fuel(told, 2);
    assert(told(q, lit) =~= Seq::<Value>::empty());
    assert(seq![outer_list(q, path)] + Seq::<Value>::empty() =~= seq![outer_list(q, path)]);
}

/// A box is told the group's value of an aggregate and of `window_start`, which
/// its parts do not say: "`window_start` and `window_end` read" the start of
/// the block (profile, "by"), and an aggregate is of the group (outcome
/// syntax). `group(..)` is told the value this copy has.
proof fn a_box_is_told_the_group(
    q: Asked,
    total: Part,
    bound: Part,
    grouping: Part,
    first: Value,
    last: Value,
)
    requires
        q.totals.dom().contains(total.at),
        bound.is == Kind::Bound(true),
        !q.totals.dom().contains(bound.at),
        q.bounds == Some((first, last)),
        grouping.is matches Kind::Call(call) && call.name@ == "group"@,
        !q.totals.dom().contains(grouping.at),
    ensures
        told(q, total) == seq![q.totals[total.at]],
        told(q, bound) == seq![first],
        grouping.is matches Kind::Call(call) && told(q, grouping) == seq![group(q, call)],
{
}

// ----- What a box is told: the review's findings -----
/// "`any` - If *any* element of the repeated field satisfies the condition, the
/// event as a whole satisfies the condition" (repeated fields): the vendor asks
/// a part inside such a test once for each element. A chain of 40 operands or
/// more is a box of ours, and at two elements it is told each one: so `X = 1
/// and X = 2` of two such tests can both hold, at the two ports of
/// `$e.about.port` (review (a) of #5729, F1).
proof fn a_box_under_any_is_told_its_element(q: Asked, part: Part, x: Value, y: Value)
    requires
        part.is matches Kind::Math(_, rest) && rest@.len() >= 40,
        !q.totals.dom().contains(part.at),
        x != y,
    ensures
        value_in(q, part, 1, Some(x)) == (q.said)(
            "yaral"@,
            told(q, part).push(x).push(Value::Str(source_at(q.query, part.at))),
        ),
        told(q, part).push(x).push(Value::Str(source_at(q.query, part.at))) != told(q, part).push(
            y,
        ).push(Value::Str(source_at(q.query, part.at))),
{
    reveal_with_fuel(value_in, 2);
    reveal_with_fuel(leaf, 2);
    reveal_with_fuel(chain, 2);
    let text = Value::Str(source_at(q.query, part.at));
    let n = told(q, part).len();
    assert(told(q, part).push(x).push(text)[n as int] == x);
    assert(told(q, part).push(y).push(text)[n as int] == y);
}

/// The same past the depth limit of ours: `any` at depth 9 is its element, and
/// the box at depth 10 is told it (review (a) of #5729, F1).
proof fn a_box_past_the_depth_is_told_its_element(q: Asked, part: Part, x: Value)
    requires
        !q.totals.dom().contains(part.at),
        !is_boolean(part.is),
    ensures
        value_in(q, part, depth_limit(), Some(x)) == (q.said)(
            "yaral"@,
            told(q, part).push(x).push(Value::Str(source_at(q.query, part.at))),
        ),
{
}

/// "`$var` // equivalent to `#var > 0`" (condition syntax): a box over `$e`, as
/// ten `not` make one, is told the count of `$e` and whether its event is
/// there, so it can tell `#e` = 1 from `#e` = 0 (review (a) of #5729, F2).
proof fn a_box_of_a_variable_is_told_its_count(q: Asked, other: Asked, part: Part)
    requires
        part.is matches Kind::Variable(name) && name@ == seq!['e'],
        !q.totals.dom().contains(part.at),
        !other.totals.dom().contains(part.at),
        q.counts.dom().contains(seq!['e']),
        other.counts.dom().contains(seq!['e']),
        q.counts[seq!['e']] == Value::Int(1),
        other.counts[seq!['e']] == Value::Int(0),
    ensures
        told(q, part) != told(other, part),
        exists_named(q, seq!['e']) && !exists_named(other, seq!['e']),
{
    assert(told(q, part)[1] == Value::Int(1));
    assert(told(other, part)[1] == Value::Int(0));
}

/// The profile's box "bare field beside an event variable" ("do not say of
/// which event such a field is"): in the search `$e.metadata.event_type =
/// "USER_LOGIN" principal.hostname = "h"`, the box of `principal.hostname` is
/// told the event and the copy of `$e` (review (a) of #5729, F3).
proof fn a_bare_field_is_told_the_events(q: Asked, part: Part, path: Path)
    requires
        part.is == Kind::Field(path),
        path.of@.len() == 0,
        !q.grouped,
        !q.totals.dom().contains(part.at),
        q.of.dom().contains(seq!['e']),
        q.of[seq!['e']].from is Events,
        forall|name: Seq<char>| #[trigger] is_event_variable(q, name) ==> name == seq!['e'],
    ensures
        bare_beside_events(q, path),
        told(q, part) == seq![field_value(q, path), Value::Map(told_events(q))],
        exists|i: int|
            0 <= i < told_events(q).len() && told_events(q)[i] == (
                seq!['e'],
                told_event(q, seq!['e']),
            ),
{
    let e = seq!['e'];
    assert(is_event_variable(q, e));
    assert(bare_beside_events(q, path)) by {
        assert(q.of.dom().contains(e) && e.len() > 0 && q.of[e].from is Events);
    }
    let r = seq![(e, told_event(q, e))];
    assert(in_order(r));
    assert forall|name: Seq<char>| #[trigger] is_event_variable(q, name) implies exists|i: int|
        0 <= i < r.len() && r[i] == (name, told_event(q, name)) by {
        assert(r[0] == (name, told_event(q, name)));
    }
    assert(lists_events(q, r));
    assert(lists_events(q, told_events(q)));
}

/// "When comparing columns in data tables that are CIDR or regular expression
/// data types, the cidr and regex keywords are optional" (data tables): each
/// column has its own type, so `in %t.ranges` and `in %t.names` do not share one
/// answer (review (a) of #5729, F6).
proof fn each_column_has_its_own_type(table: Seq<char>, a: Seq<char>, b: Seq<char>)
    requires
        a != b,
    ensures
        column_type(table, a) != column_type(table, b),
{
    let head = "yaral:column_type:"@ + table + seq!['.'];
    assert(column_type(table, a) =~= head + a);
    assert(column_type(table, b) =~= head + b);
    assert((head + a).skip(head.len() as int) =~= a);
    assert((head + b).skip(head.len() as int) =~= b);
}

// ----- Calls: the questions of Y6 (#5246, C1-C9) -----
/// "Defining two or more capture groups returns a compiler error" (functions,
/// re.capture): such a pattern has no meaning, whether or not it matches (C8).
proof fn two_groups_have_no_meaning(value: Value, pattern: Seq<char>, unknown: Value)
    requires
        many_groups(pattern, Asks::First),
        many_groups(pattern, Asks::Groups),
    ensures
        capture(value, pattern, false, unknown) == unknown,
        capture(value, pattern, true, unknown) == unknown,
{
}

/// `("PST" is not supported)` and `("EST" is not supported)`, while `"UTC"`
/// and `"GMT"` are valid (functions, timestamp.*) (C6).
proof fn pst_and_est_are_no_zones()
    ensures
        !supported_zone("PST"@),
        !supported_zone("EST"@),
        supported_zone("UTC"@),
        supported_zone("GMT"@),
{
    reveal_strlit("PST");
    reveal_strlit("EST");
    reveal_strlit("UTC");
    reveal_strlit("GMT");
    assert(!"PST"@.contains('/'));
    assert(!"EST"@.contains('/'));
    assert("PST"@ != "UTC"@ && "PST"@ != "GMT"@) by {
        assert("PST"@[0] != "UTC"@[0] && "PST"@[0] != "GMT"@[0]);
    }
    assert("EST"@ != "UTC"@ && "EST"@ != "GMT"@) by {
        assert("EST"@[0] != "UTC"@[0] && "EST"@[0] != "GMT"@[0]);
    }
}

/// The page's zone is a literal: `timestamp.get_hour(x, $zone)` has no meaning
/// here (C5), and what is no whole number has none either (C7).
proof fn a_time_needs_a_whole_number_and_a_written_zone(
    call: Call,
    args: Seq<Value>,
    unknown: Value,
    text: Seq<char>,
)
    requires
        call.name@ == "timestamp.get_hour"@,
        call.args@.len() == 2,
        call.args@[1].value matches Some(of) && of.is is Variable,
    ensures
        !settings_written(call),
        time_part("timestamp.get_hour"@, seq![Value::Str(text)], unknown) == unknown,
{
    reveal_strlit("timestamp.get_hour");
    reveal_strlit("timestamp.get_");
    reveal_strlit("re.replace");
    reveal_strlit("timestamp.get_timestamp");
    assert("timestamp.get_"@.is_prefix_of(call.name@)) by {
        assert(call.name@.subrange(0, 14) =~= "timestamp.get_"@);
    }
    assert(call.name@ != "re.replace"@) by {
        assert(call.name@[0] != "re.replace"@[0]);
    }
    assert(call.name@ != "timestamp.get_timestamp"@) by {
        assert(call.name@.len() != "timestamp.get_timestamp"@.len());
    }
}

/// "named parameters, which can be specified in any order" are the metrics
/// functions' (metrics functions): beside a function whose row is a term, a
/// named argument has no meaning here (C3).
proof fn a_named_argument_is_a_metrics_one(
    q: Asked,
    call: Call,
    args: Seq<Value>,
    unknown: Value,
    row: formal::Json,
)
    requires
        call.args@.len() == 1,
        call.args@[0].name is Some,
        defined(call.name@) == Some(Defined::Value(row)),
    ensures
        call_value(q, call, args, unknown) == unknown,
{
    assert(metric_argument(call, 0));
}

/// A metrics function's own answer is told the name of each argument, so
/// `target.user.userid: $u` and `principal.user.userid: $u` are told apart (C2).
proof fn a_metric_s_argument_is_told_its_name(q: Asked, a: Call, b: Call, args: Seq<Value>)
    requires
        args.len() == 1,
        a.args@.len() == 1,
        b.args@.len() == 1,
        a.args@[0].name is Some,
        b.args@[0].name is Some,
        a.args@[0].name->Some_0@ != b.args@[0].name->Some_0@,
    ensures
        vendor_told(q, a, args) != vendor_told(q, b, args),
{
    let x = vendor_told(q, a, args)[0];
    let y = vendor_told(q, b, args)[0];
    assert(x->List_0[0] != y->List_0[0]);
}

/// "filter:value_sum > 10" and "filter:value_sum > 20" (metrics functions) are
/// told apart, whether or not each holds of the event, as each is told its text;
/// and `*` is told apart from the text `"*"`.
proof fn a_metric_s_filter_is_told_its_text(q: Asked, a: Argument, b: Argument, v: Value, u: Value)
    requires
        is_filter(a),
        is_filter(b),
        source_at(q.query, a.value->Some_0.at) != source_at(q.query, b.value->Some_0.at),
    ensures
        vendor_told_of(q, a, v) != vendor_told_of(q, b, u),
{
    let x = vendor_told_of(q, a, v)->List_0;
    let y = vendor_told_of(q, b, u)->List_0;
    assert(x.last() != y.last());
}

/// See [`a_metric_s_filter_is_told_its_text`].
proof fn a_wildcard_is_no_text(q: Asked, of: Argument, v: Value)
    requires
        of.value is None,
    ensures
        !(vendor_told_of(q, of, v) is Str),
{
}

} // verus!
