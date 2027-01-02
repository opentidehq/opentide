//! The calls that read a column of the row by what they are (#5243): `column_ifexists("a", b)`,
//! whose name the query writes as a text, and `ingestion_time()`.
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means_as;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, one};
use vstd::prelude::*;

use super::Kql;
#[cfg(verus_keep_ghost)]
use super::frame::{
    asked, covered, goes_with, is_column, is_part, known, lemma_builtin, lemma_builtin_type, means,
    means_term, ready, walks, walks_term,
};
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{
    builtin, builtin_type, conversion_target, is_parse_json, is_window, typed_by,
};
#[cfg(verus_keep_ghost)]
use super::meaning::tables::grouped::{boxed_aggregate, is_aggregate};
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{asks, either, reading};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, constant, found, kept_as, loose, type_of};
use super::scalar::{Expressed, Row};
use super::tree::{Argument, Call, Expr, Says};
use super::types::Type;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
use crate::esql::value::stored;
use crate::form::{Constant, Term};
#[cfg(verus_keep_ghost)]
use crate::form::{Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term, term_opens};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_wider_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    Comes, comes, just, lemma_open_term_comes, lemma_plain_comes, lemma_wider_worth, worth_any,
};

/// The letters of some names.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
macro_rules! names {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The value that an argument is.
pub(in crate::kql) open spec fn said(a: Argument) -> Expr {
    match a {
        Argument::Of(e) => e,
        _ => arbitrary(),
    }
}

/// Whether a function gives a column where there is one.
pub(in crate::kql) open spec fn is_if_exists(name: Text) -> bool {
    name == "column_ifexists"@ || name == "columnifexists"@
}

/// The text that an argument is, as the query writes it there.
pub(in crate::kql) open spec fn text_written(of: Argument) -> Option<Text> {
    match of {
        Argument::Of(e) => match e.says {
            Says::Literal(l) => match l.value {
                Some((Constant::Text(text), _)) => Some(text@),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Whether a call reads a column by what it is: `column_ifexists("a", b)`, or
/// `ingestion_time()`.
pub(in crate::kql) open spec fn looks_up(c: Call) -> bool {
    ||| c.name@ == "ingestion_time"@ && c.args@.len() == 0
    ||| is_if_exists(c.name@) && c.args@.len() == 2 && text_written(c.args@[0]) is Some
        && c.args@[1] is Of
}

/// Whether the proof covers the column that such a call reads: one with a name that a module
/// writes as it is. Where the table may have it or not, either is meant, and where it has it
/// not, what the query gives instead: a constant there is no constant of the call's.
pub(in crate::kql) open spec fn covers_column(q: Asked, c: Call) -> bool {
    &&& q.group is None
    &&& is_if_exists(c.name@) ==> {
        let name = text_written(c.args@[0])->0;
        &&& doubled(name) == name
        &&& match found(q.columns, name) {
            Some(ty) => ty == Type::Str ==> q.names.contains(name),
            None => q.open || constant(q, said(c.args@[1])) is None,
        }
    }
}

/// A column of the row comes to what KQL reads there.
pub(in crate::kql) proof fn lemma_column_read(
    k: Kql,
    row: Row,
    q: Asked,
    w: World,
    at: Scope,
    name: Text,
    ty: Type,
)
    requires
        asked(k, row, q),
        asks(q, w, at),
        ty == Type::Str ==> found(q.columns, name) == Some(ty) && q.names.contains(name),
        q.group is None,
    ensures
        comes(w, means_as::Term::Field(name, None), at, meaning::read(q, name, ty)),
{
    let x = means_as::Term::Field(name, None);
    let held = column(Value::Map(q.row), name);
    let may = meaning::read(q, name, ty);
    assert(kept_as(q.stored, name) == name);
    lemma_plain_comes(w, x, at);
    assert(may(Ok(one(held)))) by {
        if loose(ty) {
            assert(just(held)(Ok(held)));
            assert(reading(held, false, one(held)));
        }
    }
    lemma_wider_worth(w, x, at, just(one(held)), may);
}

/// These names are those of no aggregate.
#[verifier::spinoff_prover]
proof fn lemma_no_aggregate(name: Text)
    requires
        name == "ingestion_time"@ || is_if_exists(name),
    ensures
        !is_aggregate(name),
{
    reveal(is_aggregate);
    reveal(boxed_aggregate);
    names!["column_ifexists" "columnifexists" "ingestion_time"];
    names!["count" "countif" "sum" "sumif" "avg" "avgif" "min" "minif" "max" "maxif" "dcount"];
    names!["dcountif" "count_distinct" "count_distinctif" "make_list" "makelist"];
    names!["make_list_if" "make_set" "makeset" "make_set_if" "stdev" "stdevif" "stdevp"];
    names!["variance" "varianceif" "variancep" "variancepif" "percentile" "anyif"];
    names!["take_anyif" "arg_max" "arg_min" "argmax" "argmin" "take_any" "any" "percentiles"];
    names!["hll_merge" "binary_all_and" "binary_all_or" "binary_all_xor" "buildschema"];
    names!["make_bag" "make_bag_if" "make_dictionary" "make_list_with_nulls" "hll" "hll_if"];
    names!["percentilesw" "percentilesw_array" "tdigest" "tdigest_merge" "covariance"];
    names!["covarianceif" "covariancep" "covariancepif" "percentilew" "percentiles_array"];
    if name == "ingestion_time"@ {
        assert(name[0] == 'i');
    } else {
        assert(name[1] == 'o' && name[2] == 'l');
    }
}

/// These names are those of no function that KQL's meaning says something else of before them.
#[verifier::spinoff_prover]
proof fn lemma_names(name: Text)
    requires
        name == "ingestion_time"@ || is_if_exists(name),
    ensures
        conversion_target(name) is None,
        !is_parse_json(name),
        !is_window(name),
        !is_aggregate(name),
        name != "abs"@ && name != "round"@ && name != "split"@ && name != "extract_all"@,
        name != "extractall"@ && name != "bag_pack"@ && name != "pack"@,
        name != "pack_dictionary"@ && name != "pack_array"@ && name != "range"@,
        name != "array_slice"@ && name != "iff"@ && name != "iif"@ && name != "case"@,
        name != "coalesce"@ && name != "strcat"@ && name != "strcat_delim"@,
        name != "substring"@ && name != "replace_string"@ && name != "replace"@,
        name != "replace_regex"@ && name != "trim"@ && name != "trim_start"@,
        name != "trim_end"@ && name != "format_datetime"@ && name != "extract"@,
        name != "extract_json"@ && name != "extractjson"@ && name != "isnull"@,
        name != "isnotnull"@ && name != "notnull"@ && name != "isempty"@,
        name != "isnotempty"@ && name != "notempty"@ && name != "not"@,
        name != "datetime_add"@ && name != "toscalar"@ && name != "materialize"@,
        name != "now"@ && name != "ago"@ && name != "bin"@ && name != "floor"@,
        name != "array_length"@ && name != "arraylength"@ && name != "array_index_of"@,
        name != "set_has_element"@,
        is_if_exists(name) ==> name != "ingestion_time"@,
{
    lemma_no_aggregate(name);
    names!["array_length" "arraylength" "array_index_of" "set_has_element"];
    names!["column_ifexists" "columnifexists" "ingestion_time" "now" "ago" "bin" "floor"];
    names!["tostring" "toint" "tolong" "toreal" "todouble" "todecimal" "tobool" "toboolean"];
    names!["todatetime" "totime" "totimespan" "toguid" "parse_json" "todynamic" "parsejson"];
    names!["prev" "next" "row_number" "row_cumsum" "abs" "round" "split" "extract_all"];
    names!["extractall" "bag_pack" "pack" "pack_dictionary" "pack_array" "range" "array_slice"];
    names!["iff" "iif" "case" "coalesce" "strcat" "strcat_delim" "substring" "replace_string"];
    names!["replace" "replace_regex" "trim" "trim_start" "trim_end" "format_datetime" "extract"];
    names!["extract_json" "extractjson" "isnull" "isnotnull" "notnull" "isempty" "isnotempty"];
    names!["notempty" "not" "datetime_add" "toscalar" "materialize"];
}

/// What a column reads as where the table has it, else what the query gives instead, and one of
/// the two where the table may have it or not.
spec fn read_or(q: Asked, name: Text, other: Expr) -> Comes {
    match found(q.columns, name) {
        Some(ty) => meaning::read(q, name, ty),
        None => if q.open {
            either(meaning::read(q, name, Type::Unknown), meaning::value(q, other))
        } else {
            meaning::value(q, other)
        },
    }
}

/// The type of such a call: that of the column, or of what the query gives instead.
#[verifier::spinoff_prover]
proof fn lemma_type_there(
    rows: RowsSay,
    name: Text,
    types: Seq<Type>,
    first: Option<Value>,
    asks_type: Option<Type>,
    columns: Seq<(Text, Type)>,
)
    requires
        is_if_exists(name) && types.len() == 2 && first is Some && first->0 is Str || name
            == "ingestion_time"@ && types.len() == 0,
    ensures
        builtin_type(rows, name, types, first, asks_type, columns) == (if types.len() == 0 {
            Type::Time
        } else {
            match found(columns, doubled(first->0->Str_0)) {
                Some(ty) => ty,
                None => types[1],
            }
        }),
{
    lemma_names(name);
    names!["datetime_diff" "datetime_part" "datepart"];
}

/// The value of it.
#[verifier::spinoff_prover]
proof fn lemma_value_there(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    writtens: Seq<bool>,
    asks_type: Option<Type>,
)
    requires
        is_if_exists(name) && args.len() == 2 && consts[0] is Some && consts[0]->0 is Str || name
            == "ingestion_time"@ && args.len() == 0,
    ensures
        builtin(q, name, args, types, consts, writtens, asks_type) == (if args.len() == 0 {
            just(one(column(Value::Map(q.row), "$arrived"@)))
        } else {
            let of = doubled(consts[0]->0->Str_0);
            match found(q.columns, of) {
                Some(ty) => meaning::read(q, of, ty),
                None => if q.open {
                    either(meaning::read(q, of, Type::Unknown), args[1])
                } else {
                    args[1]
                },
            }
        }),
{
    lemma_names(name);
}

/// What KQL means by such a call: the column, or what the query gives instead.
#[verifier::spinoff_prover]
proof fn lemma_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        looks_up(c),
        q.group is None,
    ensures
        constant(q, of) is None,
        c.args@.len() == 0 ==> type_of(q, of) == Type::Time && forall|f: Fate<Value>| #[trigger]
            just(one(column(Value::Map(q.row), "$arrived"@)))(f) ==> meaning::value(q, of)(f),
        c.args@.len() == 2 ==> {
            let name = doubled(text_written(c.args@[0])->0);
            let other = said(c.args@[1]);
            &&& type_of(q, of) == (match found(q.columns, name) {
                Some(ty) => ty,
                None => type_of(q, other),
            })
            &&& forall|f: Fate<Value>| #[trigger]
                read_or(q, name, other)(f) ==> meaning::value(q, of)(f)
        },
{
    hide(builtin);
    hide(builtin_type);
    lemma_names(c.name@);
    lemma_builtin_type(q, of, c);
    lemma_builtin(q, of, c);
    let (args, types) = (meaning::arguments(q, of), meaning::argument_types(q, of));
    let (consts, writtens) = (meaning::constants(q, c), meaning::writtens(q, c));
    if c.args@.len() == 2 {
        assert(text_written(c.args@[0]) matches Some(t) && constant(q, said(c.args@[0])) == Some(
            Value::Str(t),
        ));
        assert(consts[0] == meaning::constant_argument(q, c, 0));
        assert(args[1] == meaning::value(q, said(c.args@[1])));
        assert(types[1] == type_of(q, said(c.args@[1])));
    }
    lemma_type_there(
        q.rows,
        c.name@,
        types,
        meaning::constant_argument(q, c, 0),
        typed_by(c.args@),
        q.columns,
    );
    lemma_value_there(q, c.name@, args, types, consts, writtens, typed_by(c.args@));
}

/// `ingestion_time()` is when the row arrived.
pub(in crate::kql) proof fn lemma_arrived(k: Kql, row: Row, of: Expr, c: Call, r: Term)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        looks_up(c),
        c.args@.len() == 0,
        is_column(r, "$arrived"@, row.side),
    ensures
        walks(k, row, k, row, of, Expressed::Value(r, Type::Time)),
{
    lemma_names(c.name@);
    let x = means_as::Term::Field("$arrived"@, None);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, k)
        && means(Expressed::Value(r, Type::Time), q, w, at, of) by {
        lemma_meant(q, of, c);
        assert forall|y: means_as::Term| #[trigger] says_term(r.formal(), y) implies comes(
            w,
            y,
            at,
            meaning::value(q, of),
        ) by {
            lemma_plain_comes(w, x, at);
            lemma_wider_worth(
                w,
                x,
                at,
                just(one(column(Value::Map(q.row), "$arrived"@))),
                meaning::value(q, of),
            );
        }
    }
}

/// `column_ifexists("a", b)` of a table that has the column is the column.
pub(in crate::kql) proof fn lemma_there(k: Kql, row: Row, of: Expr, c: Call, r: Term, ty: Type)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        looks_up(c),
        c.args@.len() == 2,
        found(known(row.columns@), doubled(text_written(c.args@[0])->0)) == Some(ty),
        is_column(r, doubled(text_written(c.args@[0])->0), row.side),
    ensures
        walks(k, row, k, row, of, Expressed::Value(r, ty)),
{
    lemma_names(c.name@);
    let name = doubled(text_written(c.args@[0])->0);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, k)
        && means(Expressed::Value(r, ty), q, w, at, of) by {
        lemma_meant(q, of, c);
        lemma_column_read(k, row, q, w, at, name, ty);
        assert forall|y: means_as::Term| #[trigger] says_term(r.formal(), y) implies comes(
            w,
            y,
            at,
            meaning::value(q, of),
        ) by {
            let (read, may) = (meaning::read(q, name, ty), meaning::value(q, of));
            assert forall|f: Fate<Value>| #[trigger] read(f) implies may(f) by {
                assert(read_or(q, name, said(c.args@[1]))(f));
            }
            lemma_wider_worth(w, y, at, read, may);
        }
    }
}

/// Of a table without it, it is what the query gives instead, and where the table may have it or
/// not, one of the two.
pub(in crate::kql) proof fn lemma_instead(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    other: (Term, Type),
    field: Term,
    r: Term,
)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        looks_up(c),
        c.args@.len() == 2,
        found(known(row0.columns@), doubled(text_written(c.args@[0])->0)) is None,
        walks_term(k, row0, after, row1, said(c.args@[1]), other),
        is_column(field, doubled(text_written(c.args@[0])->0), row0.side),
        row0.open ==> is_either(r, field, other.0),
        !row0.open ==> r == other.0,
    ensures
        walks(k, row0, after, row1, of, Expressed::Value(r, other.1)),
{
    lemma_names(c.name@);
    let name = doubled(text_written(c.args@[0])->0);
    let e = said(c.args@[1]);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(
        Expressed::Value(r, other.1),
        q,
        w,
        at,
        of,
    )) by {
        assert(covered(q, e));
        if ready(q, w, k, after) {
            lemma_meant(q, of, c);
            assert(means_term(other, q, w, at, e));
            let may = meaning::value(q, of);
            let (first, second) = (meaning::read(q, name, Type::Unknown), meaning::value(q, e));
            assert forall|f: Fate<Value>| q.open && #[trigger] first(f) implies may(f) by {
                assert(read_or(q, name, e)(f));
            }
            assert forall|f: Fate<Value>| #[trigger] second(f) implies may(f) by {
                assert(read_or(q, name, e)(f));
            }
            if q.open {
                lemma_column_read(k, row0, q, w, at, name, Type::Unknown);
                assert forall|y: means_as::Term| #[trigger] says_term(r.formal(), y) implies comes(
                    w,
                    y,
                    at,
                    may,
                ) by {
                    let open = y->Open_0;
                    let of = open.candidates->0;
                    assert(of[0] == means_as::Term::Field(name, None));
                    lemma_open_term_comes(w, open, at, first, second);
                    if crate::told::second(w.env, open.id) {
                        lemma_wider_worth(w, y, at, second, may);
                    } else {
                        lemma_wider_worth(w, y, at, first, may);
                    }
                }
            } else {
                lemma_wider_worth_any(w, r, at, second, may);
            }
        }
    }
}

/// Whether a term is open between two.
pub(in crate::kql) open spec fn is_either(r: Term, one: Term, other: Term) -> bool {
    &&& get(r.formal(), "const"@) is None
    &&& get(r.formal(), "row"@) is None
    &&& forall|x: means_as::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means_as::Term::Open(of) && exists|why: Unknown|
            term_opens(of, why, one.formal(), other.formal()))
}

// ------------------------------------------------------------------ that it covers something
/// `column_ifexists("a", 0)` is covered over a table that may have such a column.
proof fn check_a_column_that_may_be_there_is_covered(q: Asked, of: Expr, c: Call, instead: Expr)
    requires
        of.says == Says::Call(c),
        c.stands is Nothing,
        c.name@ == "column_ifexists"@,
        c.args@.len() == 2,
        text_written(c.args@[0]) == Some("Actor"@),
        c.args@[1] == Argument::Of(instead),
        instead.says matches Says::Literal(literal) && literal.value matches Some((c, _))
            && crate::told::value_in(c) is Some,
        q.group is None,
        q.open && found(q.columns, "Actor"@) is None,
    ensures
        covered(q, of),
{
    names!["Actor" "column_ifexists" "columnifexists" "ingestion_time"];
    assert("Actor"@[0] == 'A');
    assert(looks_up(c));
    assert(covered(q, instead));
}

} // verus!
/// Whether a function gives a column where there is one.
#[verus_spec(r =>
    ensures
        r == is_if_exists(name@),
)]
pub(super) fn gives_if_there(name: &str) -> bool {
    name == "column_ifexists" || name == "columnifexists"
}

/// Whether a call reads a column by what it is, as the proof has it.
#[verus_spec(r =>
    ensures
        r ==> looks_up(*call),
        !r ==> !looks_up(*call),
)]
pub(super) fn is_lookup(call: &Call) -> bool {
    let name = call.name.as_str();
    if call.args.is_empty() {
        return name == "ingestion_time";
    }
    if call.args.len() != 2 || !gives_if_there(name) {
        return false;
    }
    as_written(&call.args[0]).is_some() && matches!(&call.args[1], Argument::Of(_))
}

/// The text that an argument is, where the query writes it there.
#[verus_spec(r =>
    ensures
        r matches Some(text) ==> text_written(*of) == Some(text@),
        r is None ==> text_written(*of) is None,
)]
pub(super) fn as_written(of: &Argument) -> Option<&String> {
    let Argument::Of(value) = of else {
        return None;
    };
    let Says::Literal(literal) = &value.says else {
        return None;
    };
    match &literal.value {
        Some((Constant::Text(text), _)) => Some(text),
        _ => None,
    }
}

#[verus_verify]
impl Kql<'_> {
    /// `ingestion_time()`, and `column_ifexists("a", b)`.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(one) && one == *call,
            meaning::own_function(*call) is None,
            looks_up(*call),
        ensures
            is_part(r),
            walks(*old(self), *old(row), *final(self), *final(row), *of, r),
        decreases *call,
    )]
    pub(super) fn look_up(&mut self, of: &Expr, call: &Call, row: &mut Row<'_>) -> Expressed {
        proof_decl! { let ghost k = *self; let ghost row0 = *row; }
        if call.args.is_empty() {
            let r = Term::field("$arrived", row.side);
            proof! { lemma_arrived(k, row0, *of, *call, r); }
            return Expressed::Value(r, Type::Time);
        }
        let (Some(name), Argument::Of(instead)) = (as_written(&call.args[0]), &call.args[1]) else {
            return self.lost(of.at, "an expression");
        };
        let name = stored(name);
        let field = Term::field(&name, row.side);
        if let Some(ty) = row.find(&name) {
            proof! { lemma_there(k, row0, *of, *call, field, ty); }
            return Expressed::Value(field, ty);
        }
        proof_decl! { let ghost column = field; }
        let open = row.open;
        let (other, ty) = self.term(instead, row);
        proof_decl! { let ghost made = (other, ty); }
        let r = if open {
            either_column(self.s.followed(), field, other)
        } else {
            other
        };
        proof! { lemma_instead(k, row0, *self, *row, *of, *call, made, column, r); }
        Expressed::Value(r, ty)
    }
}

/// A column of a table that may have it or not, or what the query gives instead.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        is_either(r, field, other),
)]
fn either_column(profile: &Profile, field: Term, other: Term) -> Term {
    let why = profile.unknown("column-exists");
    Term::open(&why, field, other)
}
