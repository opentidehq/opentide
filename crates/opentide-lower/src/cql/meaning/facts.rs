//! Facts of [the meaning](super) of a condition and a value, from the cases.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::*;
use vstd::prelude::*;

verus! {

// ---- Facts from the cases
// Small things that `tests/cases/cql.json` shows of rows, proved of the
// definitions above.
/// A row without columns, of which nothing is made, has no `x`.
proof fn fact_an_event_without_the_field(q: Asked)
    requires
        q.row == Seq::<(Text, Value)>::empty(),
        q.cols.made == Set::<Text>::empty(),
        q.cols.lists == Set::<Text>::empty(),
        q.cols.elements == Map::<Text, Text>::empty(),
    ensures
        field(q, "x"@) == Value::Missing,
{
    reveal_strlit("x");
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    reveal_strlit("@id");
    reveal_with_fuel(last_open, 2);
    reveal_with_fuel(column, 2);
    reveal_with_fuel(opentide_semantics::value::below, 2);
    assert(column_of("x"@) =~= "x"@);
}

/// No pattern equals a field that is not there.
proof fn fact_nothing_equals_a_missing_value(q: Asked, p: Text, numeric: bool)
    ensures
        !equals(q, Value::Missing, p, numeric),
{
    reveal(counted);
}

/// "not equals keeps events without the field", "not before a filter keeps
/// events without the field": `x!=abc` and `not x=abc`.
proof fn fact_not_equals_holds_without_the_field(
    q: Asked,
    at: ByteSpan,
    unequal: Compared,
    equal: Compared,
    inner: Box<Filter>,
)
    requires
        unequal.field matches Some(name) && name@ == "x"@,
        unequal.sign is Ne,
        unequal.value matches Operand::Text(p) && p@ == "abc"@,
        equal.field == unequal.field,
        equal.sign is Eq,
        equal.value == unequal.value,
        (*inner).is == Asks::Field(equal),
        field(q, "x"@) == Value::Missing,
    ensures
        holds(q, Filter { at, is: Asks::Field(unequal) }, 0),
        holds(q, Filter { at, is: Asks::Not(inner) }, 0),
        !holds(q, Filter { at, is: Asks::Field(equal) }, 0),
{
    reveal(counted);
    reveal_with_fuel(holds, 2);
}

/// "a star alone asks that the field is there": `x=*` does not hold without
/// `x`, and holds for an empty one.
proof fn fact_a_star_asks_for_the_field(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Eq,
        of.value matches Operand::Text(p) && p@ == "*"@,
    ensures
        field(q, "x"@) == Value::Missing ==> !holds(q, Filter { at, is: Asks::Field(of) }, 0),
        field(q, "x"@) == Value::Str(Seq::empty()) ==> holds(
            q,
            Filter { at, is: Asks::Field(of) },
            0,
        ),
{
    reveal_strlit("*");
    reveal_with_fuel(holds, 1);
    assert(all_stars("*"@));
}

/// "a parameter without a value is a star": `x=?p`.
proof fn fact_a_parameter_without_a_default_asks_for_the_field(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Eq,
        of.value matches Operand::Parameter(p) && p.default is None,
    ensures
        holds(q, Filter { at, is: Asks::Field(of) }, 0) == there(field(q, "x"@)),
{
    reveal_strlit("*");
    reveal_with_fuel(holds, 1);
    assert(all_stars("*"@));
}

/// A pattern without a `*` matches itself.
proof fn fact_a_text_matches_itself(s: Text)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != '*',
    ensures
        glob(s, pieces(s, Case::Exact)),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = pieces(s, Case::Exact);
        fact_a_text_matches_itself(s.skip(1));
        assert(p.skip(1) =~= pieces(s.skip(1), Case::Exact));
        assert(p[0] == Piece::Is(seq![s[0]]));
        assert(s.take(1) =~= seq![s[0]]);
    }
}

/// "equals is exact and case-sensitive": `x=abc` holds for `abc` and not for
/// `ABC`.
proof fn fact_equals_is_exact(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Eq,
        of.value matches Operand::Text(p) && p@ == "abc"@,
    ensures
        field(q, "x"@) == Value::Str("abc"@) ==> holds(q, Filter { at, is: Asks::Field(of) }, 0),
        field(q, "x"@) == Value::Str("ABC"@) ==> !holds(q, Filter { at, is: Asks::Field(of) }, 0),
{
    reveal_strlit("abc");
    reveal_strlit("ABC");
    reveal_with_fuel(holds, 1);
    fact_a_text_matches_itself("abc"@);
    assert(!all_stars("abc"@)) by {
        assert("abc"@[0] != '*');
    }
    assert("abc"@.skip(0) =~= "abc"@);
    assert(!writes_number("abc"@));
    assert(pieces("abc"@, Case::Exact)[0] == Piece::Is(seq!['a']));
    assert("ABC"@.take(1)[0] == 'A');
    assert(!starts("ABC"@, seq!['a']));
}

/// The last `*` of a pattern takes any rest.
proof fn fact_a_last_star_takes_the_rest(s: Text)
    ensures
        glob(s, seq![Piece::Run]),
    decreases s.len(),
{
    let end = seq![Piece::Run];
    assert(end.skip(1) =~= Seq::<Piece>::empty());
    if s.len() > 0 {
        fact_a_last_star_takes_the_rest(s.skip(1));
    } else {
        assert(glob(s, end.skip(1)));
    }
}

/// `*b*` matches `abc`.
proof fn fact_a_part_is_found()
    ensures
        glob(seq!['a', 'b', 'c'], seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run]),
{
    let p = seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run];
    assert(p.skip(1).skip(1) =~= seq![Piece::Run]);
    let c = seq!['c'];
    fact_a_last_star_takes_the_rest(c);
    let bc = seq!['b', 'c'];
    assert(bc.take(1) =~= seq!['b']);
    assert(bc.skip(1) =~= c);
    assert(glob(bc, p.skip(1)));
    assert(glob(bc, p));
    let abc = seq!['a', 'b', 'c'];
    assert(abc.skip(1) =~= bc);
}

/// It does not match `ABC`.
proof fn fact_a_part_is_in_its_case()
    ensures
        !glob(seq!['A', 'B', 'C'], seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run]),
{
    let p = seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run];
    let none = Seq::<char>::empty();
    let last = seq!['C'];
    let tail = seq!['B', 'C'];
    let big = seq!['A', 'B', 'C'];
    assert(big.skip(1) =~= tail);
    assert(tail.skip(1) =~= last);
    assert(last.skip(1) =~= none);
    assert(!starts(none, seq!['b']));
    assert(!glob(none, p.skip(1)));
    assert(!glob(none, p));
    assert(!starts(last, seq!['b'])) by {
        assert(last.take(1)[0] == 'C');
    }
    assert(!glob(last, p.skip(1)));
    assert(!glob(last, p));
    assert(!starts(tail, seq!['b'])) by {
        assert(tail.take(1)[0] == 'B');
    }
    assert(!glob(tail, p.skip(1)));
    assert(!glob(tail, p));
    assert(!starts(big, seq!['b'])) by {
        assert(big.take(1)[0] == 'A');
    }
    assert(!glob(big, p.skip(1)));
}

/// What `x like b` asks of a row: that `b` is in the text of `x`.
proof fn lemma_like_b(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Like,
        of.value matches Operand::Text(p) && p@ == "b"@,
    ensures
        holds(q, Filter { at, is: Asks::Field(of) }, 0) == text_matches(
            field(q, "x"@),
            anywhere("b"@),
            Case::Exact,
        ),
{
    hide(field);
    hide(text_matches);
    reveal_with_fuel(holds, 1);
}

/// Which texts have `b` in them.
proof fn lemma_b_anywhere(s: Text)
    ensures
        text_matches(Value::Str(s), anywhere("b"@), Case::Exact) == glob(
            s,
            seq![Piece::Run, Piece::Is(seq!['b']), Piece::Run],
        ),
{
    hide(glob);
    reveal_strlit("b");
    assert(pieces(anywhere("b"@), Case::Exact) =~= seq![
        Piece::Run,
        Piece::Is(seq!['b']),
        Piece::Run,
    ]);
}

/// "like is a part of the value": `x like b` holds for `abc` and not for `ABC`.
proof fn fact_like_is_a_part(q: Asked, at: ByteSpan, of: Compared)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Like,
        of.value matches Operand::Text(p) && p@ == "b"@,
    ensures
        field(q, "x"@) == Value::Str(seq!['a', 'b', 'c']) ==> holds(
            q,
            Filter { at, is: Asks::Field(of) },
            0,
        ),
        field(q, "x"@) == Value::Str(seq!['A', 'B', 'C']) ==> !holds(
            q,
            Filter { at, is: Asks::Field(of) },
            0,
        ),
{
    hide(field);
    hide(holds);
    hide(text_matches);
    hide(glob);
    lemma_like_b(q, at, of);
    lemma_b_anywhere(seq!['a', 'b', 'c']);
    lemma_b_anywhere(seq!['A', 'B', 'C']);
    fact_a_part_is_found();
    fact_a_part_is_in_its_case();
}

/// "not less than keeps what is not a number": `x<5` and a text that is no
/// number.
proof fn fact_a_text_is_below_nothing(q: Asked, at: ByteSpan, of: Compared, inner: Box<Filter>)
    requires
        of.field matches Some(name) && name@ == "x"@,
        of.sign is Lt,
        of.value matches Operand::Text(p) && p@ == "5"@,
        (*inner).is == Asks::Field(of),
        field(q, "x"@) == Value::Str("abc"@),
    ensures
        !holds(q, Filter { at, is: Asks::Field(of) }, 0),
        holds(q, Filter { at, is: Asks::Not(inner) }, 0),
{
    reveal(counted);
    reveal_strlit("abc");
    reveal_with_fuel(holds, 2);
    assert("abc"@.skip(0) =~= "abc"@);
    assert(number(Value::Str("abc"@)) is None);
}

/// "or binds closer than and": the tree of `a and not b or c` is `a and
/// ((not b) or c)`, and each part is one or more deeper.
proof fn fact_and_not_or(
    q: Asked,
    and: Filter,
    or: Filter,
    not: Filter,
    a: Filter,
    b: Box<Filter>,
    c: Filter,
)
    requires
        and.is matches Asks::And(of) && of@ == seq![a, or],
        or.is matches Asks::Or(of) && of@ == seq![not, c],
        not.is == Asks::Not(b),
    ensures
        holds(q, and, 0) == (holds(q, a, 1) && (!holds(q, *b, 4) || holds(q, c, 2))),
{
    reveal_with_fuel(holds, 4);
    let outer = seq![a, or];
    let inner = seq![not, c];
    assert(outer[0] == a && outer[1] == or);
    assert(inner[0] == not && inner[1] == c);
    assert(holds(q, not, 2) == !holds(q, *b, 4));
    assert(holds(q, or, 1) == (holds(q, not, 2) || holds(q, c, 2)));
}

/// `!(a == 1)` with `a` missing: the condition holds, its value is none.
proof fn fact_not_of_a_comparison_with_a_missing_field(
    q: Asked,
    not: Expr,
    paren: Expr,
    arg: Box<Arg>,
    compare: Expr,
    a: Expr,
    one_: Expr,
)
    requires
        not.is matches Kind::Not(of) && *of == paren,
        paren.is == Kind::Paren(arg),
        (*arg).is == Given::Expr(compare),
        compare.is matches Kind::Binary(parts, ops) && parts@ == seq![a, one_] && ops@ == seq![
            Operator::Eq,
        ],
        a.is matches Kind::Name(name) && name@ == "a"@,
        one_.is matches Kind::Number(n) && n@ == "1"@,
        field(q, "a"@) == Value::Missing,
    ensures
        truth(q, not, 1),
        value(q, not, 1) == Value::Missing,
{
    reveal_strlit("a");
    reveal_strlit("true");
    reveal_strlit("false");
    reveal_with_fuel(value, 4);
    reveal_with_fuel(truth, 4);
    reveal_with_fuel(folded, 2);
    reveal_with_fuel(arg_value, 2);
    reveal_with_fuel(kind, 3);
    assert(!"a"@.contains('*'));
    let ops = seq![Operator::Eq];
    assert(!ops.contains(Operator::Link));
    assert(ops.last() == Operator::Eq);
    assert(value(q, a, 5) == Value::Missing);
    assert(value(q, compare, 4) == Value::Missing);
    assert(value(q, paren, 3) == Value::Missing);
}

/// "not in keeps events without the field": `!in(x, values=[abc])`.
proof fn fact_not_in_holds_without_the_field(
    q: Asked,
    at: ByteSpan,
    name: Expr,
    values: Expr,
    listed_: Vec<Arg>,
)
    requires
        name.is matches Kind::Name(x) && x@ == "x"@,
        values.is == Kind::Array(listed_),
        listed_@.len() == 1,
        literal(q, listed_@[0]) is Some,
        settled(listed_@[0]),
        field(q, "x"@) == Value::Missing,
    ensures
        filtered(
            q,
            "in"@,
            seq![
                ("field"@, Arg { at, is: Given::Expr(name) }),
                ("values"@, Arg { at, is: Given::Expr(values) }),
            ],
            false,
            true,
            at,
            0,
        ),
{
    reveal_strlit("x");
    reveal_strlit("in");
    reveal_strlit("test");
    reveal_strlit("field");
    reveal_strlit("values");
    reveal_strlit("ignoreCase");
    reveal_strlit("wildcard");
    reveal_with_fuel(argument, 3);
    let field_arg = Arg { at, is: Given::Expr(name) };
    let values_arg = Arg { at, is: Given::Expr(values) };
    let args = seq![("field"@, field_arg), ("values"@, values_arg)];
    assert(args.skip(1) =~= seq![("values"@, values_arg)]);
    assert(args.skip(1).skip(1) =~= Seq::<(Text, Arg)>::empty());
    assert(is_parameter("in"@, "field"@));
    assert(is_parameter("in"@, "values"@));
    assert(binds("in"@, args));
    assert(argument(args, "ignoreCase"@) is None);
    assert(plain_name("x"@) == Some("x"@));
    assert(literals(q, listed_@));
    assert(all_settled(listed_@));
    assert(parameter_of(field_arg) is None && plain_field(args));
    assert("in"@ != "test"@);
    assert(in_said(q, args) == Some(false));
}

/// "free text": `*` holds for an event without any field, a word does not.
proof fn fact_free_text_of_an_empty_event(q: Asked, at: ByteSpan, star: Operand, word: Operand)
    requires
        star matches Operand::Text(p) && p@ == "*"@,
        word matches Operand::Text(p) && p@ == "evil"@,
        q.row == Seq::<(Text, Value)>::empty(),
        q.cols.event is Row,
    ensures
        holds(q, Filter { at, is: Asks::Free(star) }, 0),
        !holds(q, Filter { at, is: Asks::Free(word) }, 0),
{
    reveal_strlit("*");
    reveal_strlit("evil");
    reveal_with_fuel(holds, 1);
    assert(all_stars("*"@));
    assert(!all_stars("evil"@)) by {
        assert("evil"@[0] != '*');
    }
    let kept = Seq::<(Text, Value)>::empty().filter(|c: (Text, Value)| !own(c.0));
    reveal(Seq::filter);
    assert(kept =~= Seq::<(Text, Value)>::empty());
    assert(leaves(Value::Map(kept)) =~= Seq::<Value>::empty()) by {
        assert(opentide_semantics::value::leaves_under(kept) =~= Seq::<Seq<Value>>::empty());
        reveal_with_fuel(Seq::flatten, 1);
    }
}

/// "array:contains looks at each element up to the first gap".
proof fn fact_an_array_ends_at_its_first_gap(q: Asked)
    requires
        !q.cols.lists.contains(list_column("x"@)),
        field(q, element_field("x"@, 1)) == Value::Missing,
    ensures
        element(q, "x"@, 2) is None,
{
}

/// Past our limit a filter is a box.
proof fn fact_too_deep_is_a_box(q: Asked, filter: Filter)
    ensures
        holds(q, filter, DEPTH as nat) == unsaid(q, "filter"@, filter.at),
{
}

} // verus!
