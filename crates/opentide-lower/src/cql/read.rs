//! How a column is read, by the name that the query gives it, and as a key or a text.
//!
//! What is proved: a read has the value that `meaning` says the field holds, wherever
//! the row is `seen`, and says that it holds a number exactly when `meaning` does. A
//! key and a text are that value cast to a text, or the number itself.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, get, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, one, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, made_call};
use crate::cast::{as_a, count};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, says_term, terms_say};
use crate::placed::{plain_term, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_get_named, lemma_plain_gives, worth};
use crate::words::{Fraction, Kind};

#[cfg(verus_keep_ghost)]
use super::calm::{calm, lemma_calm_element, lemma_calm_placed, lemma_calm_worth, of_row};
#[cfg(verus_keep_ghost)]
use super::columns::{
    lemma_columns_apart, lemma_list_columns, lemma_lists, lemma_own_columns, lemma_reads,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Layout, column_of, field, index_of, is_number, item, last_open, list_column, millis,
    numbered, read,
};
use super::names::{before_open, element_written, index_of as element_index, listed};
#[cfg(verus_keep_ghost)]
use super::seen::{flat, lemma_element, lemma_seen};
use super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::{lemma_columns_of, lemma_list_array, lemma_list_columns_of, lemma_no_field_of_a_list};

verus! {

/// Where a name has a last `[`, that is what stands there.
proof fn lemma_open_at(name: Text)
    ensures
        last_open(name) >= 0 ==> last_open(name) < name.len() && name[last_open(name)] == '[',
    decreases name.len(),
{
    if name.len() > 0 && name.last() != '[' {
        lemma_open_at(name.drop_last());
    }
}

/// An array's name with `[]` behind it is the column of the array, which no field reads.
proof fn lemma_empty_brackets(cols: Layout, name: Text, base: Text)
    requires
        last_open(name) >= 0,
        name.len() > 0 && name.last() == ']',
        base == name.take(last_open(name)),
        name.len() - 2 == base.len(),
        cols.lists.contains(list_column(base)),
        !numbered(name),
    ensures
        cols.lists.contains(column_of(name)),
        of_a_list(cols, name),
        forall|q: Asked|
            q.cols == cols && !q.cols.elements.contains_key(name) ==> #[trigger] field(q, name)
                == Value::Missing,
{
    lemma_open_at(name);
    assert(name =~= base + seq!['[', ']']);
    assert(column_of(name) =~= list_column(base));
}

/// The name of an array with nothing between brackets behind it.
proof fn lemma_name_of_column(name: Text, array: Text)
    requires
        column_of(name) == list_column(array),
    ensures
        name == array + seq!['[', ']'],
        name.len() > 0 && name.last() == ']',
        last_open(name) == array.len(),
        name.take(last_open(name)) =~= array,
        !numbered(name),
{
    super::columns::lemma_list_columns(name, array);
    assert(name.drop_last() =~= array.push('['));
    assert(last_open(name.drop_last()) == array.len());
}

/// Whether a name is that of a list or of one of its elements.
pub closed spec fn of_a_list(cols: Layout, name: Text) -> bool {
    let at = last_open(name);
    (0 <= at && name.last() == ']' && cols.lists.contains(list_column(name.take(at))) && numbered(
        name,
    )) || cols.lists.contains(column_of(name))
}

/// Whether a field is known to hold a number, from the layout and its name: the
/// condition of `is_number`.
pub closed spec fn known_number(cols: Layout, name: Text) -> bool {
    &&& !cols.elements.contains_key(name)
    &&& !of_a_list(cols, name)
    &&& cols.numbers.contains(column_of(name)) || (!cols.made.contains(column_of(name)) && ((name
        == "@timestamp"@ && !cols.no_time) || (name == "@ingesttimestamp"@ && !cols.changed)))
}

/// It is what `meaning` says of a row with that layout.
pub proof fn lemma_known_number(q: Asked, name: Text)
    ensures
        known_number(q.cols, name) == is_number(q, name),
{
}

/// The element of a list column, read after the list was made one value, is the
/// element of the column, made one value.
proof fn lemma_get_of_one(v: Value, n: int)
    requires
        flat(v),
        0 <= n,
    ensures
        get(one(v), Value::Int(n)) == one(get(v, Value::Int(n))),
        one(v) is Missing ==> one(get(v, Value::Int(n))) is Missing,
{
    reveal_with_fuel(one, 3);
}

/// `get` of a value and a number gives that element of it.
pub(in crate::cql) proof fn lemma_get_at(
    e: Env,
    v: Value,
    n: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(e, means::Function::Get, seq![v, Value::Int(n)], false, inner) == Ok::<Value, Stop>(
            if v is Missing {
                Value::Missing
            } else {
                get(v, Value::Int(n))
            },
        ),
{
    reveal(call);
    reveal(function);
    let of = seq![v, Value::Int(n)];
    if v is Missing {
        assert(of[0] is Missing);
        assert(some_missing(of));
    } else {
        assert(!some_missing(of));
    }
}

/// The names that begin with `@` are the columns of their own names, and no two of
/// these are one.
proof fn lemma_names_of_the_event()
    ensures
        column_of("@timestamp"@) == "@timestamp"@,
        column_of("@ingesttimestamp"@) == "@ingesttimestamp"@,
        column_of("@id"@) == "@id"@,
        "@timestamp"@ != "@ingesttimestamp"@,
        "@timestamp"@ != "@id"@,
        "@ingesttimestamp"@ != "@id"@,
{
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    reveal_strlit("@id");
    assert("@timestamp"@.len() == 10);
    assert("@ingesttimestamp"@.len() == 16);
    assert("@id"@.len() == 3);
}

/// What the field of an element holds is that element of what its list is read as.
proof fn lemma_list_item(q: Asked, name: Text, base: Text, n: int)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(q.row, c)),
        !q.cols.elements.contains_key(name),
        last_open(name) >= 0,
        name.last() == ']',
        base == name.take(last_open(name)),
        q.cols.lists.contains(list_column(base)),
        index_of(name) == Some(n as nat),
        0 <= n,
    ensures
        field(q, name) == get(read(q, list_column(base)), Value::Int(n)),
        read(q, list_column(base)) is Missing ==> field(q, name) is Missing,
{
    lemma_list_columns(base, base);
    lemma_own_columns();
    lemma_lists(q, base);
    lemma_reads(q, list_column(base));
    let held = column(Value::Map(q.row), list_column(base));
    assert(flat(value_at(q.row, list_column(base))));
    lemma_get_of_one(held, n);
}

/// A call of `get` on a value and a number is worth that element of the value.
proof fn lemma_get_worth(
    w: World,
    r: Term,
    args: Seq<Term>,
    s: Scope,
    list: Value,
    n: int,
    v: Value,
)
    requires
        made_call(r, means::Function::Get, args),
        args.len() == 2,
        worth(w, args[0], s, list),
        worth(w, args[1], s, Value::Int(n)),
        v == (if list is Missing {
            Value::Missing
        } else {
            get(list, Value::Int(n))
        }),
    ensures
        worth(w, r, s, v),
{
    let values = seq![list, Value::Int(n)];
    assert(comes_out(w.env, means::Function::Get, values, v)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::Get, values, false, inner) == Ok::<Value, Stop>(v) by {
            lemma_get_at(w.env, list, n, inner);
        }
    }
    lemma_call_worth(w, r, means::Function::Get, args, s, values, v);
}

} // verus!

/// `get` of a value and a key.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        made_call(r, means::Function::Get, seq![list, key]),
)]
fn get_of(list: Term, key: Term) -> Term {
    let args = vec![list, key];
    proof_decl! { let ghost given = args@; }
    proof! { assert(given =~= seq![list, key]); }
    let r = Term::call("get", args);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == means::Function::Get && terms_say(each(given), xs)) by {
            lemma_get_named(each(given), x->Call_0);
        }
    }
    r
}

#[verus_verify]
impl Lowerer<'_> {
    /// A column by its name, and whether it holds a number. The branches are those of
    /// `meaning`'s `field`, in its order.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> worth(w, r.0, s, field(q, name@)),
            forall|q: Asked| #![trigger is_number(q, name@)] q.cols == cols.layout() ==> r.1 == is_number(q, name@),
            plainly(r.0.formal()),
            calm(r.0),
    )]
    pub(super) fn read(&self, name: &str, cols: &Columns, at: ByteSpan) -> (Term, bool) {
        self.read_by_name(name, cols);
        proof! {
            lemma_names_of_the_event();
            lemma_columns_of(cols.made.of(), name@);
            lemma_columns_of(cols.numbers.of(), name@);
        }
        if let Some(element) = cols.element(name) {
            let r = plain_term(&self.s, Term::element(element), at);
            proof! {
                lemma_calm_element(r, element@);
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies worth(w, r, s, field(q, name@)) by {
                    lemma_element(self.place(*cols), q, w, s, name@);
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies crate::told::gives(w, x, s, field(q, name@)) by {
                        lemma_plain_gives(w, x, s, field(q, name@));
                    }
                }
            }
            return (r, false);
        }
        if let Some(of) = self.of_list(name, cols, at) {
            return (of, false);
        }
        let numbered = cols.numbers.contains(name);
        if cols.made.contains(name) {
            // A name that begins with `$` is stored with the `$` doubled.
            let stored = stored(name);
            let r = self.column_of_row(&stored, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies worth(w, r, s, field(q, name@)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                    assert(worth(w, r, s, read(q, column_of(name@))));
                }
            }
            return (r, numbered);
        }
        if let Some(own) = self.events_own(name, cols, at) {
            return own;
        }
        let stored = stored(name);
        let r = self.column_of_row(&stored, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies worth(w, r, s, field(q, name@)) by {
                lemma_seen(self.place(*cols), q, w, s);
                assert(worth(w, r, s, read(q, column_of(name@))));
            }
        }
        (r, numbered)
    }

    /// A list or one of its elements, where the name is that of one.
    #[verus_spec(r =>
        requires
            !cols.layout().elements.contains_key(name@),
        ensures
            r is Some <==> of_a_list(cols.layout(), name@),
            r matches Some(of) ==> forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> worth(w, of, s, field(q, name@)),
            r matches Some(of) ==> plainly(of.formal()) && calm(of),
    )]
    fn of_list(&self, name: &str, cols: &Columns, at: ByteSpan) -> Option<Term> {
        proof! {
            lemma_names_of_the_event();
            lemma_no_field_of_a_list(*cols, name@);
        }
        // An array's name is what stands before the last `[`: it may have one in it.
        if let Some(base) = before_open(name) {
            proof! { lemma_list_columns_of(cols.lists.of(), base@); }
            // Only a number as an element's is written names one: `a[01]` is a field of
            // its own. `a[]` is the column of the array, which no field reads.
            if cols.lists.contains(&base) {
                if element_written(name) {
                    return Some(self.element_of(name, &base, cols, at));
                }
                // Nothing between the brackets: the name has two characters more.
                if name.unicode_len() >= 2 && name.unicode_len() - 2 == base.unicode_len() {
                    proof! { lemma_empty_brackets(cols.layout(), name@, base@); }
                    return Some(self.no_value(name, cols, at));
                }
            }
        }
        proof! {
            if cols.layout().lists.contains(column_of(name@)) {
                let a = lemma_list_array(*cols, column_of(name@));
                lemma_name_of_column(name@, a);
                lemma_list_columns_of(cols.lists.of(), a);
            }
        }
        None
    }

    /// A time or the id that the event itself has, where the name asks for one and
    /// no stage has made a column of it, with whether it holds a number.
    #[verus_spec(r =>
        requires
            !cols.layout().elements.contains_key(name@),
            !of_a_list(cols.layout(), name@),
            !cols.layout().made.contains(column_of(name@)),
        ensures
            r matches Some(own) ==> forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> worth(w, own.0, s, field(q, name@)),
            r matches Some(own) ==> own.1 == known_number(cols.layout(), name@),
            r matches Some(own) ==> plainly(own.0.formal()) && calm(own.0),
            r is None ==> known_number(cols.layout(), name@) == cols.layout().numbers.contains(column_of(name@)),
            r is None ==> forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> field(q, name@) == read(q, column_of(name@)),
    )]
    fn events_own(&self, name: &str, cols: &Columns, at: ByteSpan) -> Option<(Term, bool)> {
        proof! {
            lemma_names_of_the_event();
            lemma_columns_of(cols.numbers.of(), name@);
        }
        let numbered = cols.numbers.contains(name);
        if name == "@timestamp" {
            if cols.no_time {
                return Some((self.no_value(name, cols, at), numbered));
            }
            let r = self.millis_of("$time", at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies worth(w, r, s, field(q, name@)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                    assert(worth(w, r, s, millis(read(q, "$time"@))));
                }
            }
            return Some((r, true));
        }
        if name == "@ingesttimestamp" && !cols.changed {
            let r = self.millis_of("$arrived", at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies worth(w, r, s, field(q, name@)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                    assert(worth(w, r, s, millis(read(q, "$arrived"@))));
                }
            }
            return Some((r, true));
        }
        if name == "@id" && !cols.changed {
            let r = self.column_of_row("$id", at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies worth(w, r, s, field(q, name@)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                    assert(worth(w, r, s, read(q, "$id"@)));
                }
            }
            return Some((r, numbered));
        }
        None
    }

    /// The whole milliseconds of a column that holds a time, rounded down.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #![trigger worth(w, r, s, millis(read(q, column@)))]
                q.row == s.row ==> worth(w, r, s, millis(read(q, column@))),
            plainly(r.formal()),
            calm(r),
    )]
    fn millis_of(&self, column: &str, at: ByteSpan) -> Term {
        let from = self.column_of_row(column, at);
        let made = count(from, Duration(1_000_000), Fraction::Floor);
        let r = plain_term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #![trigger worth(w, r, s, millis(read(q, column@)))]
                q.row == s.row implies worth(w, r, s, millis(read(q, column@))) by {
                assert(worth(w, from, s, read(q, column@)));
                assert(worth(w, made, s, millis(read(q, column@))));
            }
            let value = |w: World, s: Scope| millis(read(of_row(s), column@));
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, value(w, s)) by {
                assert(worth(w, r, s, millis(read(of_row(s), column@))));
            }
            lemma_calm_worth(r, value);
        }
        r
    }

    /// No value: what a name holds that LogScale has no field for.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Missing),
            plainly(r.formal()),
            calm(r),
    )]
    pub(super) fn missing_value(&self, at: ByteSpan) -> Term {
        let made = Term::constant(Constant::Missing);
        proof_decl! { let ghost constant = made; }
        let r = plain_term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Missing) by {
                lemma_constant_worth(w, Constant::Missing, constant, s);
            }
            lemma_calm_worth(r, |w: World, s: Scope| Value::Missing);
        }
        r
    }

    /// No value, for a name that `meaning` says holds none.
    #[verus_spec(r =>
        requires
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> field(q, name@) == Value::Missing,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> worth(w, r, s, field(q, name@)),
            plainly(r.formal()),
            calm(r),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    fn no_value(&self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        self.missing_value(at)
    }

    /// A column of the row.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            calm(r),
            forall|q: Asked, w: World, s: Scope| #![trigger worth(w, r, s, read(q, name@))]
                q.row == s.row ==> worth(w, r, s, read(q, name@)),
            forall|x: means::Term| #[trigger]
                says_term(r.formal(), x) ==> x == means::Term::Field(name@, None),
    )]
    pub(super) fn column_of_row(&self, name: &str, at: ByteSpan) -> Term {
        let made = Term::field(name, None);
        proof_decl! { let ghost asked = made; }
        let r = plain_term(&self.s, made, at);
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
                == means::Term::Field(name@, None) by {
                assert(says_term(asked.formal(), x));
            }
            assert forall|q: Asked, w: World, s: Scope| #![trigger worth(w, r, s, read(q, name@))]
                q.row == s.row implies worth(w, r, s, read(q, name@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies crate::told::gives(w, x, s, read(q, name@)) by {
                    assert(says_term(asked.formal(), x));
                    lemma_plain_gives(w, x, s, read(q, name@));
                }
            }
            let value = |w: World, s: Scope| read(of_row(s), name@);
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, value(w, s)) by {
                assert(worth(w, r, s, read(of_row(s), name@)));
            }
            lemma_calm_worth(r, value);
        }
        r
    }

    /// One element of an array that is one column, by the number after the last `[`.
    #[verus_spec(r =>
        requires
            last_open(name@) >= 0,
            name@.len() > 0 && name@.last() == ']',
            base@ == name@.take(last_open(name@)),
            cols.layout().lists.contains(list_column(base@)),
            !cols.layout().elements.contains_key(name@),
            numbered(name@),
        ensures
            plainly(r.formal()),
            calm(r),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> worth(w, r, s, field(q, name@)),
    )]
    fn element_of(&self, name: &str, base: &str, cols: &Columns, at: ByteSpan) -> Term {
        let Some(index) = element_index(name) else {
            return self.no_value(name, cols, at);
        };
        let stored = listed(base);
        let list = self.column_of_row(&stored, at);
        let number = self.number_value(index, at);
        let made = get_of(list, number);
        proof_decl! { let ghost called = made; }
        let r = plain_term(&self.s, made, at);
        proof! {
            let n = index as int;
            let value = |w: World, s: Scope| {
                let held = read(of_row(s), list_column(base@));
                if held is Missing { Value::Missing } else { get(held, Value::Int(n)) }
            };
            assert forall|w: World, s: Scope| #[trigger] worth(w, called, s, value(w, s)) by {
                let held = read(of_row(s), list_column(base@));
                assert(worth(w, list, s, held));
                assert(worth(w, number, s, Value::Int(n)));
                lemma_get_worth(w, called, seq![list, number], s, held, n, value(w, s));
            }
            lemma_calm_worth(called, value);
            lemma_calm_placed(r, called);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies worth(w, r, s, field(q, name@)) by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_list_item(q, name@, base@, n);
                assert(worth(w, list, s, read(q, list_column(base@))));
                assert(worth(w, number, s, Value::Int(n)));
                lemma_get_worth(w, called, seq![list, number], s, read(q, list_column(base@)), n, field(q, name@));
            }
        }
        r
    }

    /// A number as a constant.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Int(of as int)),
            plainly(r.formal()),
            calm(r),
    )]
    fn number_value(&self, of: i64, at: ByteSpan) -> Term {
        let made = Term::constant(Constant::Int(of));
        proof_decl! { let ghost constant = made; }
        let r = plain_term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Int(of as int)) by {
                lemma_constant_worth(w, Constant::Int(of), constant, s);
            }
            lemma_calm_worth(r, |w: World, s: Scope| Value::Int(of as int));
        }
        r
    }

    /// A column as a key that puts rows together, or as a value that is told
    /// from others. A field of LogScale holds a text, so 5 and "5" are one key;
    /// what the query itself made as a number stays one.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, if known_number(cols.layout(), name@) {
                    field(q, name@)
                } else {
                    number::cast(field(q, name@), Kind::Str, None, Fraction::Cut)
                }),
    )]
    pub(super) fn key(&self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        let (read, numeric) = self.read(name, cols, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies numeric == known_number(cols.layout(), name@) by {
                lemma_known_number(q, name@);
                assert(numeric == is_number(q, name@));
            }
        }
        if numeric {
            read
        } else {
            self.text_of(read, at)
        }
    }

    /// A column as a key that is compared with one of other rows, where the same
    /// field may hold something else: always its text.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, number::cast(field(q, name@), Kind::Str, None, Fraction::Cut)),
    )]
    pub(super) fn text_key(&self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        self.text_of(self.read(name, cols, at).0, at)
    }

    /// A value as a text.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) ==>
                worth(w, r, s, number::cast(v, Kind::Str, None, Fraction::Cut)),
    )]
    pub(super) fn text_of(&self, of: Term, at: ByteSpan) -> Term {
        term(&self.s, as_a(of, Kind::Str, None), at)
    }
}
