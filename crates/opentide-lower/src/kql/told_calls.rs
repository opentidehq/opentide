//! The calls that their name and what they are given decide alone (#5243): the conversions
//! (`tostring(x)` and its like), and the functions that a row of the profile says and that
//! have no lowering of their own (`strlen(s)`, `tolower(s)`).
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::arithmetic::{all_worth, types_in};
use super::as_list::{Unlisted, as_list};
#[cfg(verus_keep_ghost)]
use super::calls::{Known, is_named, lemma_passed, passed_type, wanted};
use super::calls::{given_back, given_type, known, passed_as};
use super::convert::converted;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{
    any_type, as_listed, builtin, builtin_type, by_its_row, by_listed_row, conversion_target,
    is_parse_json, is_window, listed_arguments, reads_a_list, unlisted,
};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    asks as asked_in, by_row, converted as value_converted, read_constant, row_for,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, type_named};
#[cfg(verus_keep_ghost)]
use super::own::constant_in;
#[cfg(verus_keep_ghost)]
use super::rows::{all_given, lemma_by_row, no_constant};
use super::rows::{given, of_row_or, row_of};
use super::scalar::Expressed;
#[cfg(verus_keep_ghost)]
use super::texts::mapped_text;
use super::types::Type;
use crate::fill::asks;
#[cfg(verus_keep_ghost)]
use crate::fill::{Hole, has};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
use crate::profile::{Given, Lowers, Profile, Row};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_wider_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, worth_any};

/// What decides a call.
#[verus_verify]
pub(super) enum Way {
    /// It is a conversion to this type.
    To(Type),
    /// The profile's row of its name says it.
    Row,
}

verus! {

/// Whether a function converts its one argument by the row of the two types alone.
pub(in crate::kql) open spec fn converts(name: Text) -> bool {
    conversion_target(name) is Some && name != "todecimal"@ && name != "totime"@
}

/// Whether nothing but a row of the profile says what a function is.
pub(in crate::kql) open spec fn is_a_row(name: Text) -> bool {
    &&& forall|of: Known| !#[trigger] is_named(of, name)
    &&& conversion_target(name) is None
    &&& name != "toscalar"@
    &&& name != "materialize"@
}

/// Whether a function of this many arguments has a row of values: one that gives a value and
/// reads each argument as one.
pub(in crate::kql) open spec fn has_row(rows: RowsSay, name: Text, n: nat) -> bool {
    row_for(rows, "function"@, name, n) matches Some(row) && !row.test && (
    row.template matches Some(t) ==> forall|i: usize| !#[trigger] has(t, Hole::Test(i)))
}

/// The type of such a call.
pub(in crate::kql) open spec fn told_type(rows: RowsSay, name: Text, types: Seq<Type>) -> Type {
    if conversion_target(name) is Some {
        conversion_target(name)->0
    } else if name == "abs"@ && types.len() == 1 && types[0] == Type::Int {
        Type::Long
    } else {
        match row_for(rows, "function"@, name, types.len()) {
            Some(row) => match row.gives {
                Some(gives) => if gives == "all"@ {
                    any_type(types)
                } else if gives == "first"@ {
                    types[0]
                } else {
                    type_named(gives)
                },
                None => Type::Unknown,
            },
            None => Type::Unknown,
        }
    }
}

/// What it comes to.
pub(in crate::kql) open spec fn told(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> Comes {
    if conversion_target(name) is Some {
        value_converted(q, args[0], types[0], conversion_target(name)->0)
    } else {
        by_listed_row(q, name, args, types, consts)
    }
}

/// Whether the type that a row gives is told by its arguments' types as they stand: a row
/// that gives the type of what it is given converts none of them. A function gives a string
/// where its row says so.
pub(in crate::kql) open spec fn gives_told(rows: RowsSay, name: Text, types: Seq<Type>) -> bool {
    row_for(rows, "function"@, name, types.len()) matches Some(row) && {
        &&& row.gives matches Some(gives) ==> gives != "last"@ && (gives == "all"@ || gives
            == "first"@ ==> forall|i: int|
            0 <= i < types.len() ==> passed_type(row.takes, i, #[trigger] types[i]) == types[i])
        &&& told_type(rows, name, types) == Type::Str ==> row.gives == Some("string"@)
    }
}

/// Whether the proof covers a call of a function with arguments of these types, which the
/// query does not write.
#[verifier::opaque_outside_module]
pub(in crate::kql) open spec fn is_told(rows: RowsSay, name: Text, types: Seq<Type>) -> bool {
    ||| types.len() == 1 && converts(name)
    ||| types.len() > 0 && is_a_row(name) && has_row(rows, name, types.len()) && gives_told(
        rows,
        name,
        types,
    )
}

/// Whether the row of a function makes no constant, whatever it is given: it computes, or it
/// is a box.
pub(in crate::kql) open spec fn computes(rows: RowsSay, name: Text, n: nat) -> bool {
    row_for(rows, "function"@, name, n) matches Some(row) && (row.template matches Some(t) ==> get(
        t,
        "call"@,
    ) is Some || get(t, "choose"@) is Some)
}

/// Whether a row takes an argument as it stands where it is a constant: of the type that the
/// row names, or of one of which no constant is read while translating.
pub(in crate::kql) open spec fn goes_as(
    takes: Seq<Text>,
    i: int,
    ty: Type,
    c: Option<Value>,
) -> bool {
    match c {
        None => true,
        Some(c) => passed_type(takes, i, ty) == ty || read_constant(
            ty,
            passed_type(takes, i, ty),
            c,
        ) is None,
    }
}

/// Whether the proof covers a call of such a function with arguments of these types, of which
/// the query writes these.
pub(in crate::kql) open spec fn is_told_so(
    rows: RowsSay,
    name: Text,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> bool {
    &&& is_told(rows, name, types)
    &&& consts.len() == types.len()
    &&& (forall|i: int| 0 <= i < consts.len() ==> #[trigger] consts[i] is None) || {
        &&& is_a_row(name)
        &&& computes(rows, name, types.len())
        &&& forall|i: int|
            0 <= i < consts.len() ==> goes_as(
                row_for(rows, "function"@, name, types.len())->0.takes,
                i,
                types[i],
                #[trigger] consts[i],
            )
    }
}

/// The constants that some terms are.
pub(in crate::kql) open spec fn consts_in(all: Seq<(Term, Type)>) -> Seq<Option<Value>> {
    all.map_values(|one: (Term, Type)| constant_in(one.0))
}

/// Whether each of some terms is a constant that can be read or none.
pub(in crate::kql) open spec fn all_settled(all: Seq<(Term, Type)>) -> bool {
    forall|i: int|
        0 <= i < all.len() ==> constant_in((#[trigger] all[i]).0) is Some || no_constant(
            all[i].0.formal(),
        )
}

/// What decides a call is what [`is_told`] asks.
pub(in crate::kql) open spec fn is_way(
    way: Option<Way>,
    rows: RowsSay,
    name: Text,
    n: nat,
) -> bool {
    match way {
        Some(Way::To(to)) => n == 1 && converts(name) && conversion_target(name) == Some(to),
        Some(Way::Row) => n > 0 && is_a_row(name) && has_row(rows, name, n),
        None => !(n == 1 && converts(name)) && !(n > 0 && is_a_row(name) && has_row(rows, name, n)),
    }
}

/// Whether what is made of some values is the call of a name with them.
pub(in crate::kql) open spec fn is_the_call(
    rows: RowsSay,
    name: Text,
    all: Seq<(Term, Type)>,
    r: (Term, Type),
) -> bool {
    is_told_so(rows, name, types_in(all), consts_in(all)) && all_settled(all) ==> {
        &&& r.1 == told_type(rows, name, types_in(all))
        &&& no_constant(r.0.formal())
        &&& forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
            #![trigger asked_in(q, w, at), all_worth(w, at, all, vs)]
            q.rows == rows && asked_in(q, w, at) && all_worth(w, at, all, vs) ==> worth_any(
                w,
                r.0,
                at,
                told(q, name, vs, types_in(all), consts_in(all)),
            )
    }
}

/// Whether a value is one of a call as it is read as a list, where it is: what
/// [`as_list`] makes of it.
spec fn is_listed(name: Text, i: int, was: (Term, Type), is: (Term, Type)) -> bool {
    &&& is.1 == was.1
    &&& is.0 == was.0 || no_constant(is.0.formal())
    &&& plainly(is.0.formal())
    &&& forall|w: World, at: Scope, a: Comes|
        #![trigger worth_any(w, was.0, at, a)]
        worth_any(w, was.0, at, a) ==> worth_any(
            w,
            is.0,
            at,
            if reads_a_list(name, i) {
                as_listed(unlisted(name), a, was.1, constant_in(was.0))
            } else {
                a
            },
        )
}

/// Whether each of them is.
spec fn are_listed(name: Text, was: Seq<(Term, Type)>, is: Seq<(Term, Type)>) -> bool {
    &&& is.len() == was.len()
    &&& forall|i: int| 0 <= i < is.len() ==> #[trigger] is_listed(name, i, was[i], is[i])
}

/// What is covered of a call is covered of its values as they are listed.
proof fn lemma_listed_told(rows: RowsSay, name: Text, was: Seq<(Term, Type)>, is: Seq<(Term, Type)>)
    requires
        are_listed(name, was, is),
        is_told_so(rows, name, types_in(was), consts_in(was)),
        all_settled(was),
    ensures
        types_in(is) =~= types_in(was),
        is_told_so(rows, name, types_in(is), consts_in(is)),
        all_settled(is),
{
    assert forall|i: int| 0 <= i < is.len() implies (#[trigger] is[i]).1 == was[i].1 && (
    constant_in(is[i].0) == constant_in(was[i].0) || constant_in(is[i].0) is None) by {
        assert(is_listed(name, i, was[i], is[i]));
    }
    assert(types_in(is) =~= types_in(was));
    let (before, after) = (consts_in(was), consts_in(is));
    assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i] == before[i]
        || after[i] is None by {
        assert(is[i].1 == was[i].1);
    }
    assert forall|i: int| 0 <= i < is.len() implies constant_in((#[trigger] is[i]).0) is Some
        || no_constant(is[i].0.formal()) by {
        assert(is_listed(name, i, was[i], is[i]));
    }
    if !(forall|i: int| 0 <= i < before.len() ==> #[trigger] before[i] is None) {
        let takes = row_for(rows, "function"@, name, types_in(was).len())->0.takes;
        assert forall|i: int| 0 <= i < after.len() implies goes_as(
            takes,
            i,
            types_in(is)[i],
            #[trigger] after[i],
        ) by {
            assert(after[i] == before[i] || after[i] is None);
            assert(goes_as(takes, i, types_in(was)[i], before[i]));
        }
    } else {
        assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i] is None by {
            assert(after[i] == before[i] || after[i] is None);
            assert(before[i] is None);
        }
    }
}

/// The listed values come to what the meaning's arguments do.
proof fn lemma_listed_worth(
    w: World,
    at: Scope,
    name: Text,
    was: Seq<(Term, Type)>,
    is: Seq<(Term, Type)>,
    vs: Seq<Comes>,
)
    requires
        are_listed(name, was, is),
        all_worth(w, at, was, vs),
    ensures
        all_worth(w, at, is, listed_arguments(name, vs, types_in(was), consts_in(was))),
{
    let listed = listed_arguments(name, vs, types_in(was), consts_in(was));
    assert forall|i: int| 0 <= i < is.len() implies worth_any(
        w,
        (#[trigger] is[i]).0,
        at,
        listed[i],
    ) by {
        assert(is_listed(name, i, was[i], is[i]));
        assert(worth_any(w, was[i].0, at, vs[i]));
        assert(types_in(was)[i] == was[i].1);
        assert(consts_in(was)[i] == constant_in(was[i].0));
    }
}

/// What is told is a conversion or what a row alone says.
pub(in crate::kql) proof fn lemma_told_name(rows: RowsSay, name: Text, types: Seq<Type>)
    ensures
        is_told(rows, name, types) ==> conversion_target(name) is Some || is_a_row(name),
{
}

/// What nothing decides is not told.
pub(in crate::kql) proof fn lemma_no_way(rows: RowsSay, name: Text, types: Seq<Type>)
    requires
        is_way(None, rows, name, types.len()),
    ensures
        !is_told(rows, name, types),
{
}

/// The names that KQL's meaning tells apart from the conversions.
proof fn lemma_apart(name: Text)
    requires
        converts(name),
    ensures
        !is_parse_json(name),
        !is_window(name),
{
    reveal_strlit("tostring");
    reveal_strlit("toint");
    reveal_strlit("tolong");
    reveal_strlit("toreal");
    reveal_strlit("todouble");
    reveal_strlit("tobool");
    reveal_strlit("toboolean");
    reveal_strlit("todatetime");
    reveal_strlit("totimespan");
    reveal_strlit("toguid");
    reveal_strlit("parse_json");
    reveal_strlit("todynamic");
    reveal_strlit("parsejson");
    reveal_strlit("prev");
    reveal_strlit("next");
    reveal_strlit("row_number");
    reveal_strlit("row_cumsum");
    assert(name[0] == 't' && name[1] == 'o');
    assert("todynamic"@[2] == 'd' && "todynamic"@[3] == 'y');
}

/// A function that only a row says is none of those with a meaning of their own.
proof fn lemma_a_row(name: Text)
    requires
        is_a_row(name),
    ensures
        !is_parse_json(name),
        !is_window(name),
        forall|
            q: Asked,
            args: Seq<Comes>,
            types: Seq<Type>,
            consts: Seq<Option<Value>>,
            written: Seq<bool>,
            typed: Option<Type>,
        | #[trigger]
            builtin(q, name, args, types, consts, written, typed) == by_listed_row(
                q,
                name,
                args,
                types,
                consts,
            ),
        forall|
            rows: RowsSay,
            types: Seq<Type>,
            first: Option<Value>,
            typed: Option<Type>,
            columns: Seq<(Text, Type)>,
        |
            types.len() > 0 ==> #[trigger] builtin_type(rows, name, types, first, typed, columns)
                == told_type(rows, name, types),
{
    assert(!is_named(Known::ParseJson, name));
    assert(!is_named(Known::IsEmpty(false), name) && !is_named(Known::IsEmpty(true), name));
    assert(!is_named(Known::IsNull(false), name) && !is_named(Known::IsNull(true), name));
    assert(!is_named(Known::Not, name) && !is_named(Known::Now, name));
    assert(!is_named(Known::Ago, name) && !is_named(Known::IngestionTime, name));
    assert(!is_named(Known::Bin, name) && !is_named(Known::FormatDatetime, name));
    assert(!is_named(Known::DatetimeAdd, name) && !is_named(Known::DatetimeDiff, name));
    assert(!is_named(Known::DatetimePart, name) && !is_named(Known::Case, name));
    assert(!is_named(Known::Iff, name) && !is_named(Known::Coalesce, name));
    assert(!is_named(Known::ColumnIfExists, name) && !is_named(Known::Round, name));
    assert(!is_named(Known::RowNumber, name) && !is_named(Known::Prev, name));
    assert(!is_named(Known::Next, name) && !is_named(Known::RowCumsum, name));
    assert(!is_named(Known::Strcat, name) && !is_named(Known::StrcatDelim, name));
    assert(!is_named(Known::Substring, name) && !is_named(Known::Split, name));
    assert(!is_named(Known::ReplaceString, name) && !is_named(Known::ReplaceRegex, name));
    assert(!is_named(Known::Replace, name) && !is_named(Known::Trim(true, true), name));
    assert(!is_named(Known::Trim(true, false), name) && !is_named(Known::Trim(false, true), name));
    assert(!is_named(Known::Extract, name) && !is_named(Known::ExtractAll, name));
    assert(!is_named(Known::ArraySlice, name) && !is_named(Known::ExtractJson, name));
    assert(!is_named(Known::BagPack, name) && !is_named(Known::PackArray, name));
    assert(!is_named(Known::Range, name));
}

/// What KQL means by a call that is told, and its type.
pub(in crate::kql) proof fn lemma_told(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_told_so(q.rows, name, types, consts),
        args.len() == types.len(),
    ensures
        types.len() > 0,
        !is_parse_json(name),
        !is_window(name),
        builtin(q, name, args, types, consts, written, typed) == told(q, name, args, types, consts),
        builtin_type(q.rows, name, types, consts[0], typed, q.columns) == told_type(
            q.rows,
            name,
            types,
        ),
{
    if types.len() == 1 && converts(name) {
        lemma_apart(name);
    } else {
        lemma_a_row(name);
    }
}

/// What the arguments of a call by a row come to, as the row takes them.
spec fn taken(q: Asked, takes: Seq<Text>, args: Seq<Comes>, types: Seq<Type>) -> Seq<Comes> {
    Seq::new(args.len(), |i: int| value_converted(q, args[i], types[i], wanted(takes, i, types[i])))
}

/// They are what the meaning of the call has.
proof fn lemma_taken(q: Asked, name: Text, args: Seq<Comes>, types: Seq<Type>)
    requires
        args.len() == types.len(),
        row_for(q.rows, "function"@, name, args.len()) is Some,
    ensures
        by_its_row(q, name, args, types) == by_row(
            q,
            "function"@,
            name,
            taken(q, row_for(q.rows, "function"@, name, args.len())->0.takes, args, types),
        ),
{
    let of = row_for(q.rows, "function"@, name, args.len())->0;
    let own = Seq::new(
        args.len(),
        |i: int|
            if of.takes.len() == 0 {
                args[i]
            } else {
                let want = if i < of.takes.len() {
                    of.takes[i]
                } else {
                    of.takes.last()
                };
                if want == "any"@ {
                    args[i]
                } else {
                    value_converted(q, args[i], types[i], type_named(want))
                }
            },
    );
    assert(own =~= taken(q, of.takes, args, types));
}

/// Whether what is given to a row is each of these values, converted to the type it is
/// passed as.
spec fn passes(
    rows: RowsSay,
    takes: Seq<Text>,
    all: Seq<(Term, Type)>,
    given: Seq<Given>,
    types: Seq<Type>,
) -> bool {
    &&& given.len() == types.len() <= all.len()
    &&& forall|i: int|
        0 <= i < given.len() ==> types[i] == passed_type(takes, i, (#[trigger] all[i]).1)
    &&& forall|i: int|
        0 <= i < given.len() ==> (#[trigger] given[i]).test is None && plainly(
            given[i].term.formal(),
        )
    &&& forall|i: int, q: Asked, w: World, at: Scope, may: Comes|
        #![trigger given[i], asked_in(q, w, at), worth_any(w, all[i].0, at, may)]
        0 <= i < given.len() && goes_as(takes, i, all[i].1, constant_in(all[i].0)) && q.rows == rows
            && asked_in(q, w, at) && worth_any(w, all[i].0, at, may) ==> worth_any(
            w,
            given[i].term,
            at,
            value_converted(q, may, all[i].1, passed_type(takes, i, all[i].1)),
        )
}

/// They are what the meaning's arguments come to.
proof fn lemma_passes(
    q: Asked,
    w: World,
    at: Scope,
    takes: Seq<Text>,
    all: Seq<(Term, Type)>,
    given: Seq<Given>,
    types: Seq<Type>,
    vs: Seq<Comes>,
)
    requires
        passes(q.rows, takes, all, given, types),
        given.len() == all.len(),
        asked_in(q, w, at),
        all_worth(w, at, all, vs),
        forall|i: int|
            0 <= i < all.len() ==> goes_as(takes, i, (#[trigger] all[i]).1, constant_in(all[i].0)),
    ensures
        all_given(w, at, given, taken(q, takes, vs, types_in(all))),
{
    let args = taken(q, takes, vs, types_in(all));
    assert forall|i: int| 0 <= i < args.len() implies super::meaning::values::given_as(
        w,
        at,
        #[trigger] given[i],
        args[i],
    ) by {
        let (x, ty) = all[i];
        assert(worth_any(w, x, at, vs[i]));
        lemma_passed(q, takes, i, ty, vs[i]);
        lemma_wider_worth_any(
            w,
            given[i].term,
            at,
            value_converted(q, vs[i], ty, passed_type(takes, i, ty)),
            args[i],
        );
    }
}

} // verus!

/// The type of a conversion that its row alone decides.
#[verus_spec(r =>
    ensures
        r == (if converts(name@) { conversion_target(name@) } else { None }),
)]
fn target_of(name: &str) -> Option<Type> {
    if name == "todecimal" || name == "totime" {
        None
    } else if name == "tostring" {
        Some(Type::Str)
    } else if name == "toint" {
        Some(Type::Int)
    } else if name == "tolong" {
        Some(Type::Long)
    } else if name == "toreal" || name == "todouble" {
        Some(Type::Real)
    } else if name == "tobool" || name == "toboolean" {
        Some(Type::Bool)
    } else if name == "todatetime" {
        Some(Type::Time)
    } else if name == "totimespan" {
        Some(Type::Span)
    } else if name == "toguid" {
        Some(Type::Guid)
    } else {
        None
    }
}

/// Whether a row gives a value and reads each argument as one.
#[verus_spec(r =>
    ensures
        r == (!(row.lowers.says() is Test) && match row.lowers.says() {
            crate::profile::LowersSays::Term(t) => forall|i: usize| !#[trigger] has(t, Hole::Test(i)),
            _ => true,
        }),
)]
fn is_of_values(row: &Row) -> bool {
    match &row.lowers {
        Lowers::Test(_) => false,
        Lowers::Term(template) => {
            let tests = asks(template).tests;
            proof! {
                if tests@.len() > 0 {
                    assert(tests@.contains(tests@[0]));
                    assert(has(template.formal(), Hole::Test(tests@[0])));
                } else {
                    assert forall|i: usize| !#[trigger] has(template.formal(), Hole::Test(i)) by {
                        assert(!tests@.contains(i));
                    }
                }
            }
            tests.is_empty()
        }
        _ => true,
    }
}

/// What decides a call of a name with so many arguments; `None` where that is more than the
/// name and what it is given.
#[verus_spec(r =>
    ensures
        is_way(r, profile.says().rows, name@, count as nat),
)]
pub(super) fn way_of(profile: &Profile, name: &str, count: usize) -> Option<Way> {
    if let Some(to) = target_of(name) {
        return if count == 1 { Some(Way::To(to)) } else { None };
    }
    if count == 0
        || name == "todecimal"
        || name == "totime"
        || name == "toscalar"
        || name == "materialize"
        || known(name).is_some()
    {
        return None;
    }
    match row_of(profile, "function", name, count) {
        Some(row) if is_of_values(row) => Some(Way::Row),
        _ => None,
    }
}

/// Whether a row computes, or is a box.
#[verus_spec(r =>
    ensures
        r ==> (row matches Some(of) && match of.lowers.says() {
            crate::profile::LowersSays::Term(t) => get(t, "call"@) is Some || get(t, "choose"@) is Some,
            crate::profile::LowersSays::Test(_) => false,
            _ => true,
        }),
        row is Some && !(row->0.lowers.says() is Test) && (row->0.lowers.says() matches crate::profile::LowersSays::Term(t) ==> get(t, "call"@) is Some || get(t, "choose"@) is Some) ==> r,
)]
fn makes_no_constant(row: Option<&Row>) -> bool {
    match row {
        Some(of) => match &of.lowers {
            Lowers::Term(template) => template.computes(),
            Lowers::Test(_) => false,
            _ => true,
        },
        None => false,
    }
}

/// Whether one of some values is a constant.
#[verus_spec(r =>
    ensures
        r ==> exists|i: int| 0 <= i < all@.len() && !no_constant((#[trigger] all@[i]).0.formal()),
)]
fn has_constant(all: &[(Term, Type)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i].0.as_constant().is_some() {
            proof! { assert(!no_constant(all@[i as int].0.formal())); }
            return true;
        }
        i += 1;
    }
    false
}

/// The values as a row takes them, and their types then.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        r.0@.len() == all@.len(),
        passes(profile.says().rows, takes@.map_values(|s: String| s@), all@, r.0@, r.1@),
)]
fn passed(profile: &Profile, takes: &[String], all: Vec<(Term, Type)>) -> (Vec<Given>, Vec<Type>) {
    let mut out: Vec<Given> = Vec::with_capacity(all.len());
    let mut types: Vec<Type> = Vec::with_capacity(all.len());
    proof_decl! { let ghost whole = all@; let ghost named = takes@.map_values(|s: String| s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == whole,
            named == takes@.map_values(|s: String| s@),
            forall|i: int| 0 <= i < whole.len() ==> plainly((#[trigger] whole[i]).0.formal()),
            out@.len() == iter.index(),
            passes(profile.says().rows, named, whole, out@, types@),
    ))]
    for one in all {
        proof! { assert(one == whole[iter.index() as int]); }
        let (term, ty) = one;
        let to = passed_as(takes, out.len(), ty);
        let term = if ty.is(to) {
            term
        } else {
            converted(profile, term, ty, to)
        };
        out.push(given(term));
        types.push(to);
    }
    (out, types)
}

/// What a call makes of its values.
#[verus_spec(r =>
    requires
        is_way(Some(way), profile.says().rows, name@, all@.len()),
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        plainly(r.0.formal()),
        is_the_call(profile.says().rows, name@, all@, r),
)]
pub(super) fn called(
    profile: &Profile,
    way: Way,
    name: &str,
    mut all: Vec<(Term, Type)>,
) -> (Term, Type) {
    proof_decl! { let ghost whole = all@; let ghost rows = profile.says().rows; }
    if let Way::To(to) = way {
        return match all.pop() {
            Some((term, from)) => {
                proof_decl! { let ghost given = term; }
                let r = converted(profile, term, from, to);
                proof! {
                    assert(types_in(whole)[0] == from);
                    assert(whole[0] == (given, from));
                    let cs = consts_in(whole);
                    assert(cs[0] == constant_in(whole[0].0) && !is_a_row(name@));
                    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                        #![trigger asked_in(q, w, at), all_worth(w, at, whole, vs)]
                        q.rows == rows && asked_in(q, w, at) && all_worth(w, at, whole, vs) && constant_in(whole[0].0) is None
                            implies worth_any(w, r, at, told(q, name@, vs, types_in(whole), consts_in(whole))) by {
                        assert(worth_any(w, whole[0].0, at, vs[0]));
                    }
                }
                (r, to)
            }
            None => (Term::constant(crate::form::Constant::Missing), to),
        };
    }
    said_by_row(profile, name, all)
}

/// Whether [`reads_a_list`] holds of a name and the number of an argument.
#[verus_spec(r =>
    ensures
        r == reads_a_list(name@, i as int),
)]
fn reads_list_at(name: &str, i: usize) -> bool {
    name == "array_concat"
        || name == "array_concat::made"
        || name == "set_union"
        || (i == 0
            && (name == "array_length"
                || name == "arraylength"
                || name == "array_index_of"
                || name == "set_has_element"))
}

/// The values of a call, each that KQL reads as a list as [`as_list`] makes it.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        are_listed(name@, all@, r@),
)]
fn lists_made(name: &str, all: Vec<(Term, Type)>) -> Vec<(Term, Type)> {
    let kind = if name == "array_length" || name == "arraylength" {
        Unlisted::Nothing
    } else if name == "array_index_of" || name == "set_has_element" {
        Unlisted::Bag
    } else {
        Unlisted::Empty
    };
    let mut out: Vec<(Term, Type)> = Vec::with_capacity(all.len());
    proof_decl! { let ghost whole = all@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == whole,
            kind == unlisted(name@),
            forall|i: int| 0 <= i < whole.len() ==> plainly((#[trigger] whole[i]).0.formal()),
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] is_listed(name@, i, whole[i], out@[i]),
    ))]
    for one in all {
        proof! { assert(one == whole[iter.index() as int]); }
        proof_decl! { let ghost before = out@; }
        let (term, ty) = one;
        let term = if reads_list_at(name, out.len()) {
            as_list(term, ty, kind)
        } else {
            term
        };
        out.push((term, ty));
        proof! {
            assert forall|i: int| 0 <= i < out@.len() implies #[trigger] is_listed(name@, i, whole[i], out@[i]) by {
                if i < before.len() {
                    assert(out@[i] == before[i]);
                    assert(is_listed(name@, i, whole[i], before[i]));
                }
            }
        }
    }
    out
}

/// What the profile's row of a function makes of values, or a box of them.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        plainly(r.0.formal()),
        !converts(name@) ==> is_the_call(profile.says().rows, name@, all@, r),
)]
pub(super) fn said_by_row(profile: &Profile, name: &str, all: Vec<(Term, Type)>) -> (Term, Type) {
    proof_decl! { let ghost asked_of = all@; let ghost rows = profile.says().rows; }
    let all = lists_made(name, all);
    proof_decl! { let ghost whole = all@; }
    proof! {
        assert forall|i: int| 0 <= i < whole.len() implies plainly((#[trigger] whole[i]).0.formal()) by {
            assert(is_listed(name@, i, asked_of[i], whole[i]));
        }
    }
    let found = row_of(profile, "function", name, all.len());
    let none: Vec<String> = Vec::new();
    let takes: &[String] = match found {
        Some(row) => &row.takes,
        None => &none,
    };
    let written = has_constant(&all);
    let constant = written && !makes_no_constant(found);
    let whole_abs = name == "abs" && all.len() == 1 && matches!(all[0].1, Type::Int);
    let (given, types) = passed(profile, takes, all);
    let said: Option<&str> = match found {
        Some(row) => match &row.gives {
            Some(one) => Some(one.as_str()),
            None => None,
        },
        None => None,
    };
    let kind = if whole_abs {
        // As measured, `abs` of an `int` is a `long`.
        Type::Long
    } else {
        given_type(said, &types, 0)
    };
    proof_decl! { let ghost (parts, named) = (given@, takes@.map_values(|s: String| s@)); }
    let term = of_row_or(found, name, given, Why::Unsupported, constant);
    proof_decl! { let ghost made = term; }
    let r = match given_back(term, false, kind) {
        Expressed::Value(term, _) => term,
        // No row of values gives one.
        Expressed::Test(test) => Term::bool(test),
    };
    proof! {
        let ts = types_in(whole);
        let cs = consts_in(whole);
        if !converts(name@) && is_told_so(rows, name@, types_in(asked_of), consts_in(asked_of)) && all_settled(asked_of) {
            lemma_listed_told(rows, name@, asked_of, whole);
            assert forall|i: int| 0 <= i < whole.len() implies goes_as(named, i, (#[trigger] whole[i]).1, constant_in(whole[i].0)) by {
                assert(cs[i] == constant_in(whole[i].0) && ts[i] == whole[i].1);
            }
            let row = row_for(rows, "function"@, name@, whole.len())->0;
            if written {
                let i = choose|i: int| 0 <= i < whole.len() && !no_constant((#[trigger] whole[i]).0.formal());
                assert(constant_in(whole[i].0) is Some && cs[i] is Some);
                assert(computes(rows, name@, whole.len()));
            }
            assert(!constant);
            if row.gives == Some("all"@) || row.gives == Some("first"@) {
                assert forall|i: int| 0 <= i < ts.len() implies types@[i] == #[trigger] ts[i] by {
                    assert(types@[i] == passed_type(named, i, whole[i].1));
                }
                assert(types@ =~= ts);
            }
            assert(kind == told_type(rows, name@, ts));
            lemma_the_row(rows, name@, whole, parts, types@, named, found, made, r, kind);
            assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                #![trigger asked_in(q, w, at), all_worth(w, at, asked_of, vs)]
                q.rows == rows && asked_in(q, w, at) && all_worth(w, at, asked_of, vs) implies worth_any(
                    w,
                    r,
                    at,
                    told(q, name@, vs, types_in(asked_of), consts_in(asked_of)),
                ) by {
                let ts0 = types_in(asked_of);
                let listed = listed_arguments(name@, vs, ts0, consts_in(asked_of));
                lemma_listed_worth(w, at, name@, asked_of, whole, vs);
                assert(asked_in(q, w, at) && all_worth(w, at, whole, listed));
                assert(told(q, name@, vs, ts0, consts_in(asked_of)) == by_its_row(q, name@, listed, ts0));
            }
        }
    }
    (r, kind)
}

verus! {

/// What the row gives back is the call.
proof fn lemma_the_row(
    rows: RowsSay,
    name: Text,
    whole: Seq<(Term, Type)>,
    parts: Seq<Given>,
    types: Seq<Type>,
    takes: Seq<Text>,
    found: Option<&Row>,
    made: Term,
    r: Term,
    gives: Type,
)
    requires
        is_a_row(name),
        whole.len() > 0,
        passes(rows, takes, whole, parts, types),
        parts.len() == whole.len(),
        super::rows::is_row(found, row_for(rows, "function"@, name, whole.len())),
        found is Some,
        takes == row_for(rows, "function"@, name, whole.len())->0.takes,
        super::rows::makes_row(made, found, name, parts),
        forall|i: int|
            0 <= i < whole.len() ==> goes_as(
                takes,
                i,
                (#[trigger] whole[i]).1,
                constant_in(whole[i].0),
            ),
        gives == Type::Str ==> row_for(rows, "function"@, name, whole.len())->0.gives == Some(
            "string"@,
        ),
        r.formal() == made.formal() || (gives == Type::Str && forall|
            w: World,
            at: Scope,
            may: Comes,
        | #[trigger]
            worth_any(w, made, at, may) ==> worth_any(w, r, at, mapped_text(may))),
    ensures
        forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
            #![trigger asked_in(q, w, at), all_worth(w, at, whole, vs)]
            q.rows == rows && asked_in(q, w, at) && all_worth(w, at, whole, vs) ==> worth_any(
                w,
                r,
                at,
                by_its_row(q, name, vs, types_in(whole)),
            ),
{
    let ts = types_in(whole);
    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
        #![trigger asked_in(q, w, at), all_worth(w, at, whole, vs)]
        q.rows == rows && asked_in(q, w, at) && all_worth(w, at, whole, vs) implies worth_any(
        w,
        r,
        at,
        by_its_row(q, name, vs, ts),
    ) by {
        lemma_passes(q, w, at, takes, whole, parts, types, vs);
        let args = taken(q, takes, vs, ts);
        lemma_by_row(q, w, at, made, found, "function"@, name, parts, args);
        lemma_taken(q, name, vs, ts);
        let more = by_row(q, "function"@, name, args);
        assert(by_its_row(q, name, vs, ts) == more);
        if r.formal() != made.formal() {
            lemma_wider_worth_any(w, r, at, mapped_text(more), more);
        } else {
            lemma_wider_worth_any(w, r, at, more, more);
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Way, called, way_of};
    use crate::form::{Constant, Term};
    use crate::kql::profile;
    use crate::kql::types::Type;

    /// The term of a call of one column, and its type.
    fn of_a_column(name: &str, ty: Type) -> (String, Type) {
        let profile = profile().unwrap();
        let way = way_of(profile, name, 1).unwrap();
        let (term, gives) = called(profile, way, name, vec![(Term::field("g", None), ty)]);
        (format!("{:?}", term.draft()), gives)
    }

    #[test]
    fn a_box_that_gives_a_string_gives_the_empty_one_for_null() {
        let (term, gives) = of_a_column("gettype", Type::Long);
        assert!(term.contains("gettype") && term.contains("coalesce"));
        assert!(matches!(gives, Type::Str));
        // No other type has a value for null.
        assert!(!of_a_column("isnan", Type::Real).0.contains("coalesce"));
    }

    #[test]
    fn a_row_that_computes_does_so_of_what_the_query_writes() {
        let profile = profile().unwrap();
        let of = |name: &str, all: Vec<(Term, Type)>| {
            let way = way_of(profile, name, all.len()).unwrap();
            format!("{:?}", called(profile, way, name, all).0.draft())
        };
        let days = (Term::constant(Constant::Int(-1)), Type::Long);
        let time = (Term::field("t", None), Type::Time);
        let made = of("startofday", vec![time, days]);
        assert!(made.contains("multiply") && !made.contains("box"), "{made}");
        assert!(
            !of(
                "startofday",
                vec![(Term::constant(Constant::Time(0)), Type::Time)]
            )
            .contains("box")
        );
    }

    #[test]
    fn abs_of_an_int_is_a_long() {
        assert!(matches!(of_a_column("abs", Type::Int).1, Type::Long));
        assert!(matches!(of_a_column("abs", Type::Real).1, Type::Real));
    }

    #[test]
    fn what_reads_more_than_its_values_has_no_way() {
        let profile = profile().unwrap();
        for (name, count) in [
            ("todecimal", 1),
            ("totime", 1),
            ("tostring", 0),
            ("tostring", 2),
            ("strcat", 1),
            ("isempty", 1),
            ("no_such_function", 1),
        ] {
            assert!(way_of(profile, name, count).is_none(), "{name}");
        }
        assert!(matches!(
            way_of(profile, "tolong", 1),
            Some(Way::To(Type::Long))
        ));
        for (name, count) in [
            ("strlen", 1),
            ("array_length", 1),
            ("arraylength", 1),
            ("set_has_element", 2),
            ("bag_keys", 1),
        ] {
            let way = way_of(profile, name, count);
            assert!(matches!(way, Some(Way::Row)), "{name}");
        }
    }
}
