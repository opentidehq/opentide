//! What stands on a side of a comparison: a field of the event, or a
//! transformer of one, with the type libsinsp gives it.
//!
//! What is proved: a side is refused, or left to the host, exactly where
//! [`meaning::side`](super::meaning) says so, and any other has the type that
//! says and a term that is worth [`meaning::value`](super::meaning) for every
//! event.
use opentide_falco::catalog::Catalog;
use opentide_falco::compile::{FieldError, resolve};
use opentide_falco::expr::Expr;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, one};
use vstd::prelude::*;

use super::Definitions;
#[cfg(verus_keep_ghost)]
use super::constant::is_sized;
#[cfg(verus_keep_ghost)]
use super::limit::{most_nested, nesting};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Beyond, Found, Side, Sort, argument, change_of, changed, changing, counted, is_ancestor,
    part, side, text_in, transformer_in, type_of, value, values_in, written_field,
};
use super::number::whole_number;
#[cfg(verus_keep_ghost)]
use crate::called::{
    after_last, all_worth, in_case, lemma_mapped_worth, over_each, per_text, together,
};
use crate::called::{
    after_the_last_slash, bytes, concat, in_ascii_case, join, mapped, size, with_between,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_plain_gives, value_in, worth};
use crate::words::{Depends, Repeats};

/// The names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The type of a value, as libsinsp declares it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    Text,
    /// A whole number, with whether it is signed and how many bits it has.
    Number {
        signed: bool,
        bits: u8,
    },
    /// A number that may be written as the name of a service.
    Port,
    Bool,
    Address,
    Network,
    Bytes,
    /// Of a source whose fields are not listed.
    Unknown,
}

/// How many values a field gives, and how a comparison reads them.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Many {
    One,
    /// A list field: `in` asks every value, `intersects` one.
    List,
    /// An ancestor field without an index: any ancestor.
    Ancestors,
    /// `fd.ip` and its like: either end of the connection.
    Ends,
    /// `fd.net`: either end, and `in` reads the first value only.
    Nets,
}

/// One side of a comparison.
#[verus_verify]
#[expect(
    clippy::struct_excessive_bools,
    reason = "facts that do not exclude each other"
)]
pub(super) struct Operand {
    pub term: Term,
    pub ty: Ty,
    /// libsinsp's name for the type, which two fields have to share.
    pub declared: String,
    pub many: Many,
    /// A list field that may have no value and still be there.
    pub may_be_empty: bool,
    /// A field that cannot be compared with another field.
    pub no_rhs: bool,
    /// A field no transformer takes.
    pub no_transformer: bool,
    /// The field's name, where it is one and no transformer of one.
    pub field: Option<String>,
    /// Whether `tolower`, `toupper` or `basename` made it.
    pub changed: bool,
    /// Whether it is a list, or may be one.
    pub may_list: bool,
}

/// Why a side of a comparison is not a term: the box that stands for the test.
#[verus_verify]
pub(super) struct Cannot {
    pub name: String,
    pub why: Why,
    pub kind: Kind,
}

/// Who decides what is not a term.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// Nobody: Falco refuses the rule.
    Refused,
    /// The host, by the event alone.
    ByEvent,
    /// The host, by anything.
    ByAnything,
    /// Nobody asked: it is past a limit of this lowering.
    TooDeep,
}

#[verus_verify]
impl Cannot {
    #[verus_spec(r =>
        ensures
            r.name@ == name@,
            r.why == why,
            r.kind == kind,
    )]
    pub(super) fn new(name: &str, why: Why, kind: Kind) -> Self {
        Self {
            name: name.to_owned(),
            why,
            kind,
        }
    }
}

#[verus_verify]
impl Cannot {
    /// Its box, over what it reads.
    #[verus_spec(r =>
        ensures
            r.name@ == self.name@,
            r.args == args,
            r.reads == if self.kind is ByEvent { Some(Depends::Args) } else { None },
            r.same_answer == if self.kind is ByEvent { Some(Repeats::Always) } else { None },
    )]
    pub(super) fn over(&self, args: Vec<Argument>) -> Boxed {
        let mut of = Boxed::new(&self.name, self.why, args);
        if matches!(self.kind, Kind::ByEvent) {
            of.reads = Some(Depends::Args);
            of.same_answer = Some(Repeats::Always);
        }
        of
    }
}

/// What Falco's table of fields says of a field.
#[verus_verify]
enum Listed {
    NoTable,
    Nowhere,
    Refused,
    Field(Row),
}

/// A row of that table.
#[verus_verify]
struct Row {
    base: String,
    declared: String,
    list: bool,
    no_rhs: bool,
    no_transformer: bool,
}

verus! {

/// What an operand says it is.
pub open(super) spec fn sort_of(o: Operand) -> Sort {
    Sort {
        ty: o.ty,
        declared: o.declared@,
        many: o.many,
        may_be_empty: o.may_be_empty,
        no_rhs: o.no_rhs,
        no_transformer: o.no_transformer,
        field: text_in(o.field),
        changed: o.changed,
        may_list: o.may_list,
    }
}

/// Whether an operand is that side, and its term that value for every event.
pub open(super) spec fn is_operand(o: Operand, d: Definitions, e: Expr) -> bool {
    &&& side(d, e) == Side::Known(sort_of(o))
    &&& is_sized(o.ty)
    &&& plainly(o.term.formal())
    &&& forall|w: World, at: Scope| #[trigger] worth(w, o.term, at, value(d, at.row, e))
}

/// What only the host can answer, by what this says.
pub open(super) spec fn beyond(of: Cannot) -> Beyond {
    if of.kind is ByEvent {
        meaning::by_event(of.name@)
    } else {
        meaning::by_anything(of.name@)
    }
}

/// Whether a side is no term for this reason. `TooDeep` says
/// nothing of the side: what gives it says how deep the expression nests
/// ([`limit::nesting`](super::limit)).
pub open(super) spec fn cannot_be(of: Cannot, side: Side) -> bool {
    match of.kind {
        Kind::Refused => side is Refused,
        Kind::ByEvent | Kind::ByAnything => side == Side::Beyond(beyond(of)),
        Kind::TooDeep => true,
    }
}

/// Whether that is what a side was made.
pub open(super) spec fn is_side(r: Result<Operand, Cannot>, d: Definitions, e: Expr) -> bool {
    match r {
        Ok(o) => is_operand(o, d, e),
        Err(of) => cannot_be(of, side(d, e)),
    }
}

/// What the table says, as the meaning has it.
spec fn found(of: Listed) -> Found {
    match of {
        Listed::NoTable => Found::NoTable,
        Listed::Nowhere => Found::Nowhere,
        Listed::Refused => Found::Refused,
        Listed::Field(row) => Found::Field(
            meaning::Row {
                base: row.base@,
                declared: row.declared@,
                list: row.list,
                no_rhs: row.no_rhs,
                no_transformer: row.no_transformer,
            },
        ),
    }
}

} // verus!

/// Looks a field up in Falco's table.
// unproved(vendor): the table is libsinsp's and the plugins', read by `opentide-falco`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        found(r) == meaning::table_of_fields(meaning::source_of(*d), name@, text_in(*arg)),
)]
#[expect(
    clippy::ref_option,
    reason = "the meaning speaks of the field of the tree"
)]
fn look_up(d: &Definitions, name: &str, arg: &Option<String>) -> Listed {
    let catalog = Catalog::cached();
    let source = d.source.as_str();
    match resolve(catalog, source, name, arg.as_deref()) {
        Ok(of) => Listed::Field(Row {
            base: of.field.name.clone(),
            declared: of.ty.clone(),
            list: of.list,
            no_rhs: of.field.no_rhs,
            no_transformer: of.field.no_transformer,
        }),
        // A plugin whose fields nobody listed.
        Err(_) if catalog.source(source).is_none() => Listed::NoTable,
        Err(FieldError::Unknown) => Listed::Nowhere,
        Err(FieldError::Argument(_)) => Listed::Refused,
    }
}

/// The type of a libsinsp type name.
#[verus_spec(r =>
    ensures
        r == type_of(name@),
        is_sized(r),
)]
fn ty(name: &str) -> Ty {
    let (signed, bits) = if name == "BOOL" {
        return Ty::Bool;
    } else if name == "INT8" {
        (true, 8)
    } else if name == "INT16" {
        (true, 16)
    } else if name == "INT32" || name == "DOUBLE" {
        // A real field takes a whole number of 32 bits.
        (true, 32)
    } else if name == "INT64" || name == "FD" || name == "PID" || name == "ERRNO" {
        (true, 64)
    } else if name == "UINT8" || name == "FLAGS8" || name == "ENUMFLAGS8" || name == "SIGTYPE" {
        (false, 8)
    } else if name == "UINT16" || name == "FLAGS16" || name == "ENUMFLAGS16" || name == "SYSCALLID"
    {
        (false, 16)
    } else if name == "UINT32"
        || name == "FLAGS32"
        || name == "ENUMFLAGS32"
        || name == "MODE"
        || name == "UID"
        || name == "GID"
    {
        (false, 32)
    } else if name == "UINT64" || name == "RELTIME" || name == "ABSTIME" {
        (false, 64)
    } else if name == "PORT" {
        return Ty::Port;
    } else if name == "IPADDR" || name == "IPV4ADDR" || name == "IPV6ADDR" {
        return Ty::Address;
    } else if name == "IPNET" || name == "IPV4NET" || name == "IPV6NET" {
        return Ty::Network;
    } else if name == "BYTEBUF" {
        return Ty::Bytes;
    } else if name == "DYN" {
        return Ty::Unknown;
    } else {
        return Ty::Text;
    };
    Ty::Number { signed, bits }
}

/// A field as it is written, with its argument.
#[verus_spec(r =>
    ensures
        r@ == written_field(name@, text_in(*arg)),
)]
#[expect(
    clippy::ref_option,
    reason = "the meaning speaks of the field of the tree"
)]
fn as_written(name: &str, arg: &Option<String>) -> String {
    let mut all = name.to_owned();
    if let Some(arg) = arg {
        all.push('[');
        all.push_str(arg.as_str());
        all.push(']');
        proof! {
            letters!["[" "]"];
            assert(all@ =~= written_field(name@, Some(arg@)));
        }
    }
    all
}

/// The argument of a field as libsinsp keeps it.
#[verus_spec(r =>
    ensures
        text_in(r) == meaning::index_of(name@, text_in(*arg)),
)]
#[expect(
    clippy::ref_option,
    reason = "the meaning speaks of the field of the tree"
)]
fn index_of(name: &str, arg: &Option<String>) -> Option<String> {
    let of = arg.as_ref()?;
    // An ancestor field takes -1 as no index, however it is written.
    if ancestors(name) && name != "proc.aenv" && whole_number(of.as_str(), true, 32) == Some(-1) {
        return None;
    }
    Some(of.clone())
}

/// How many values a field has, by its name.
#[verus_spec(r =>
    ensures
        forall|row: meaning::Row| row.base == base@ && row.list == list ==> r == #[trigger] meaning::many_of(row, indexed),
)]
fn many(base: &str, list: bool, indexed: bool) -> Many {
    if base == "fd.ip" || base == "fd.port" || base == "fd.proto" {
        Many::Ends
    } else if base == "fd.net" {
        Many::Nets
    } else if !indexed && ancestors(base) {
        Many::Ancestors
    } else if list {
        Many::List
    } else {
        Many::One
    }
}

/// Whether a field asks of a process's ancestors.
#[verus_spec(r =>
    ensures
        r == is_ancestor(base@),
)]
fn ancestors(base: &str) -> bool {
    base == "proc.aname"
        || base == "proc.apid"
        || base == "proc.aexe"
        || base == "proc.aexepath"
        || base == "proc.acmdline"
        || base == "proc.aenv"
}

/// A field of the event.
#[verus_spec(r =>
    ensures
        match r {
            Ok(o) => meaning::field_side(*d, name@, text_in(*arg)) == Side::Known(sort_of(o)) && is_sized(o.ty)
                && plainly(o.term.formal()) && forall|w: World, at: Scope| #[trigger] worth(w, o.term, at, one(column(Value::Map(at.row), written_field(name@, meaning::index_of(name@, text_in(*arg)))))),
            Err(of) => !(of.kind is TooDeep) && cannot_be(of, meaning::field_side(*d, name@, text_in(*arg))),
        },
)]
#[expect(
    clippy::ref_option,
    reason = "the meaning speaks of the field of the tree"
)]
fn field(d: &Definitions, name: &str, arg: &Option<String>) -> Result<Operand, Cannot> {
    let kept = index_of(name, arg);
    let written = as_written(name, &kept);
    let indexed = kept.is_some();
    let mut of = Operand {
        term: column_of(written.as_str()),
        ty: Ty::Unknown,
        declared: String::new(),
        many: Many::One,
        may_be_empty: false,
        no_rhs: false,
        no_transformer: false,
        field: None,
        changed: false,
        may_list: false,
    };
    let row = match look_up(d, name, arg) {
        Listed::NoTable => {
            of.may_list = true;
            of.field = Some(written);
            return Ok(of);
        }
        Listed::Nowhere => {
            let cannot = Cannot::new(written.as_str(), Why::Unresolved, Kind::ByAnything);
            return Err(cannot);
        }
        Listed::Refused => {
            return Err(Cannot::new(written.as_str(), Why::Closed, Kind::Refused));
        }
        Listed::Field(row) => row,
    };
    let base = row.base.as_str();
    if base == "evt.around" {
        // The events around this one.
        return Err(Cannot::new(base, Why::Unsupported, Kind::ByAnything));
    }
    if base == "evt.rawarg" {
        // Its type is the argument's, which the event says.
        return Err(Cannot::new(base, Why::Unsupported, Kind::ByEvent));
    }
    if base == "proc.aenv" && indexed {
        // Which ancestors an argument picks is not said.
        let cannot = Cannot::new(written.as_str(), Why::Unsupported, Kind::ByEvent);
        return Err(cannot);
    }
    of.ty = ty(row.declared.as_str());
    of.many = many(base, row.list, indexed);
    // A process with no open file has no types, and the field is there.
    of.may_be_empty = base == "fd.types" && !indexed;
    of.may_list = matches!(of.many, Many::List);
    of.no_rhs = row.no_rhs;
    of.no_transformer = row.no_transformer;
    of.declared = row.declared;
    of.field = Some(written);
    Ok(of)
}

/// The column of a field.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, one(column(Value::Map(at.row), name@))),
)]
pub(super) fn column_of(name: &str) -> Term {
    let r = Term::field(name, None);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, one(column(Value::Map(at.row), name@))) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, one(column(Value::Map(at.row), name@))) by {
                lemma_plain_gives(w, x, at, one(column(Value::Map(at.row), name@)));
            }
        }
    }
    r
}

/// A text, or a number, that the condition writes.
#[verus_spec(r =>
    requires
        value_in(of) is Some,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, value_in(of)->0),
)]
fn literal(of: Constant) -> Term {
    proof_decl! { let ghost given = of; }
    let r = Term::constant(of);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, value_in(given)->0) by {
            lemma_constant_worth(w, given, r, at);
        }
    }
    r
}

/// One text.
#[verus_spec(r =>
    ensures
        r.term == term,
        Side::Known(sort_of(r)) == meaning::a_text(),
)]
fn a_text(term: Term) -> Operand {
    made(term, Ty::Text, "CHARBUF")
}

/// What `len` gives.
#[verus_spec(r =>
    ensures
        r.term == term,
        Side::Known(sort_of(r)) == meaning::a_count(),
        is_sized(r.ty),
)]
fn a_count(term: Term) -> Operand {
    let ty = Ty::Number {
        signed: false,
        bits: 64,
    };
    made(term, ty, "UINT64")
}

#[verus_spec(r =>
    ensures
        r.term == term,
        sort_of(r) == meaning::plain_sort(ty, declared@),
)]
fn made(term: Term, ty: Ty, declared: &str) -> Operand {
    Operand {
        term,
        ty,
        declared: declared.to_owned(),
        many: Many::One,
        may_be_empty: false,
        no_rhs: false,
        no_transformer: false,
        field: None,
        changed: false,
        may_list: false,
    }
}

/// A transformer.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Transformer {
    Val,
    Lower,
    Upper,
    Basename,
    Len,
    Concat,
    Join,
    Base64,
    GetOpt,
}

#[verus_verify]
impl Transformer {
    #[verus_spec(r =>
        ensures
            r == transformer_in(name@),
    )]
    fn read(name: &str) -> Option<Self> {
        let of = if name == "val" {
            Self::Val
        } else if name == "tolower" {
            Self::Lower
        } else if name == "toupper" {
            Self::Upper
        } else if name == "basename" {
            Self::Basename
        } else if name == "len" {
            Self::Len
        } else if name == "concat" {
            Self::Concat
        } else if name == "join" {
            Self::Join
        } else if name == "b64" {
            Self::Base64
        } else if name == "getopt" {
            Self::GetOpt
        } else {
            return None;
        };
        Some(of)
    }
}

verus! {

/// Whether it changes texts and nothing else.
pub open spec fn is_change(how: Transformer) -> bool {
    how is Lower || how is Upper || how is Basename
}

} // verus!

/// A term changed so.
#[verus_spec(r =>
    requires
        is_change(how),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, term, at, v) ==> worth(w, r, at, change_of(how, false, v)),
)]
fn change(term: Term, how: Transformer) -> Term {
    proof_decl! { let ghost given = term; }
    let r = match how {
        Transformer::Lower => in_ascii_case(term, false),
        Transformer::Upper => in_ascii_case(term, true),
        _ => after_the_last_slash(term),
    };
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, given, at, v) implies worth(w, r, at, change_of(how, false, v)) by {
            let u = change_of(how, false, v);
            match how {
                Transformer::Lower => assert(u == per_text(v, |s: Text| Value::Str(in_case(s, false)))),
                Transformer::Upper => assert(u == per_text(v, |s: Text| Value::Str(in_case(s, true)))),
                _ => assert(u == per_text(v, |s: Text| Value::Str(after_last(s, '/')))),
            }
        }
    }
    r
}

/// Each value of a list changed so.
#[verus_spec(r =>
    requires
        is_change(how),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, term, at, v) ==> worth(w, r, at, change_of(how, true, v)),
)]
fn change_each(term: Term, how: Transformer) -> Term {
    proof_decl! { let ghost given = term; }
    let it = Term::element("it");
    proof_decl! { let ghost element = it; }
    let make = change(it, how);
    let r = mapped(term, "it", make);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, given, at, v) implies worth(w, r, at, change_of(how, true, v)) by {
            let f = |x: Value| per_text(x, |s: Text| changing(how, s));
            assert forall|i: int| 0 <= i < listed(v).len() implies worth(w, make, at.element(0, "it"@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                let x = listed(v)[i];
                let there = at.element(0, "it"@, x);
                assert(worth(w, element, there, x)) by {
                    assert forall|t: means::Term| #[trigger] says_term(element.formal(), t) implies gives(w, t, there, x) by {
                        lemma_plain_gives(w, t, there, x);
                    }
                }
                assert(worth(w, make, there, change_of(how, false, x)));
            }
            lemma_mapped_worth(w, r, given, "it"@, make, at, v, f);
            assert(over_each(v, f) == change_of(how, true, v)) by {
                assert(listed(v).map_values(f) =~= listed(v).map_values(|x: Value| per_text(x, |s: Text| changing(how, s))));
            }
        }
    }
    r
}

/// An argument of a transformer.
#[verus_spec(r =>
    ensures
        match r {
            Ok(o) => is_operand(o, *d, *of) && argument(side(*d, *of)) == side(*d, *of),
            Err(c) => cannot_be(c, argument(side(*d, *of))),
        },
        r matches Err(why) ==> (why.kind is TooDeep ==> nesting(*of) > left),
    decreases left, 1nat
)]
fn taken(d: &Definitions, of: &Expr, left: usize) -> Result<Operand, Cannot> {
    let it = operand(d, of, left)?;
    if it.no_transformer {
        return Err(Cannot::new("transformer", Why::Closed, Kind::Refused));
    }
    Ok(it)
}

/// A field, a constant or a transformer of them. `left` is how much deeper they
/// may nest.
#[verus_spec(r =>
    ensures
        is_side(r, *d, *of),
        r matches Err(why) ==> (why.kind is TooDeep ==> nesting(*of) > left),
    decreases left, 0nat
)]
pub(super) fn operand(d: &Definitions, of: &Expr, left: usize) -> Result<Operand, Cannot> {
    proof! {
        if let Expr::Transformer { values, .. } = of {
            if values@.len() > 0 {
                lemma_nested(*values, values@.len(), 0);
            }
        }
    }
    if left == 0 {
        return Err(Cannot::new("transformer", Why::Unsupported, Kind::TooDeep));
    }
    match of {
        Expr::Field { name, arg, .. } => {
            let r = field(d, name.as_str(), arg)?;
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
                    assert(worth(w, r.term, at, one(column(Value::Map(at.row), written_field(name@, meaning::index_of(name@, text_in(*arg)))))));
                }
            }
            Ok(r)
        }
        Expr::Value(text, _) => {
            let text = Constant::Text(text.clone());
            proof_decl! { let ghost given = text; }
            let r = a_text(literal(text));
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
                    assert(worth(w, r.term, at, value_in(given)->0));
                }
            }
            Ok(r)
        }
        Expr::Transformer { arg: Some(_), .. } => {
            Err(Cannot::new("getopt", Why::Unsupported, Kind::ByEvent))
        }
        Expr::Transformer {
            name,
            values,
            arg: None,
            ..
        } => match Transformer::read(name.as_str()) {
            Some(Transformer::GetOpt) => {
                Err(Cannot::new("getopt", Why::Unsupported, Kind::ByEvent))
            }
            Some(Transformer::Base64) => Err(Cannot::new("b64", Why::Unsupported, Kind::ByEvent)),
            Some(Transformer::Concat) if values.len() >= 2 => joined_all(d, of, left - 1),
            Some(Transformer::Join) if values.len() == 2 => joined_by(d, of, left - 1),
            Some(Transformer::Val) if values.len() == 1 => {
                let inner = &values[0];
                if matches!(inner, Expr::Field { .. }) {
                    let r = operand(d, inner, left - 1)?;
                    proof! {
                        assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
                            assert(worth(w, r.term, at, value(*d, at.row, *inner)));
                        }
                    }
                    Ok(r)
                } else {
                    Err(Cannot::new("val", Why::Closed, Kind::Refused))
                }
            }
            Some(Transformer::Len) if values.len() == 1 => len(d, of, left - 1),
            None | Some(Transformer::Concat | Transformer::Join) => {
                Err(Cannot::new(name.as_str(), Why::Closed, Kind::Refused))
            }
            Some(how) if values.len() == 1 => {
                let it = taken(d, &values[0], left - 1)?;
                proof_decl! { let ghost before = it; }
                let r = changed_so(it, how)?;
                proof! {
                    assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
                        assert(worth(w, before.term, at, value(*d, at.row, values@[0])));
                    }
                }
                Ok(r)
            }
            _ => Err(Cannot::new(name.as_str(), Why::Closed, Kind::Refused)),
        },
        _ => Err(Cannot::new("transformer", Why::Closed, Kind::Refused)),
    }
}

/// `len`.
#[verus_spec(r =>
    requires
        of matches Expr::Transformer { name, values, arg: None, .. } && values@.len() == 1 && transformer_in(name@) == Some(Transformer::Len),
    ensures
        is_side(r, *d, *of),
        r matches Err(why) ==> (why.kind is TooDeep ==> nesting(*of) > left + 1),
    decreases left, 2nat
)]
fn len(d: &Definitions, of: &Expr, left: usize) -> Result<Operand, Cannot> {
    let Expr::Transformer { values, .. } = of else {
        return Err(Cannot::new("len", Why::Unsupported, Kind::TooDeep));
    };
    let inner = &values[0];
    proof! { lemma_nested(*values, values@.len(), 0); }
    if let Expr::TransformerList(items, _) = inner {
        if items.is_empty() {
            let none = Constant::Int(0);
            proof_decl! { let ghost given = none; }
            let r = a_count(literal(none));
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
                    assert(worth(w, r.term, at, value_in(given)->0));
                }
            }
            return Ok(r);
        }
        return Err(Cannot::new("len", Why::Closed, Kind::Refused));
    }
    let it = taken(d, inner, left)?;
    proof_decl! { let ghost before = it; }
    let r = length_of(it)?;
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
            assert(worth(w, before.term, at, value(*d, at.row, *inner)));
        }
    }
    Ok(r)
}

/// `len` of a side: the bytes of a text, or how many values a list has.
#[verus_spec(r =>
    requires
        !it.no_transformer,
    ensures
        match r {
            Ok(o) => counted(Side::Known(sort_of(it))) == Side::Known(sort_of(o)) && is_sized(o.ty)
                && plainly(o.term.formal()) && forall|w: World, at: Scope, v: Value| #[trigger] worth(w, it.term, at, v) ==> worth(w, o.term, at, meaning::length_of(it.many is List, v)),
            Err(c) => !(c.kind is TooDeep) && cannot_be(c, counted(Side::Known(sort_of(it)))),
        },
)]
fn length_of(it: Operand) -> Result<Operand, Cannot> {
    match (it.many, it.ty) {
        (Many::List, _) => Ok(a_count(size(it.term))),
        (Many::One, Ty::Text | Ty::Bytes) => Ok(a_count(bytes(it.term))),
        // The number of its values, or the bytes of its text.
        (_, Ty::Unknown) => Err(Cannot::new("len", Why::Unresolved, Kind::ByEvent)),
        _ => Err(Cannot::new("len", Why::Closed, Kind::Refused)),
    }
}

/// The same side with each of its texts changed.
#[verus_spec(r =>
    requires
        !it.no_transformer,
        is_change(how),
    ensures
        match r {
            Ok(o) => changed(Side::Known(sort_of(it))) == Side::Known(sort_of(o)) && is_sized(o.ty)
                && plainly(o.term.formal()) && forall|w: World, at: Scope, v: Value| #[trigger] worth(w, it.term, at, v) ==> worth(w, o.term, at, change_of(how, it.many is List, v)),
            Err(c) => !(c.kind is TooDeep) && cannot_be(c, changed(Side::Known(sort_of(it)))),
        },
)]
fn changed_so(it: Operand, how: Transformer) -> Result<Operand, Cannot> {
    let refused = matches!(it.many, Many::Ancestors | Many::Ends | Many::Nets);
    if refused || !matches!(it.ty, Ty::Text | Ty::Unknown) {
        return Err(Cannot::new("transformer", Why::Closed, Kind::Refused));
    }
    let term = if matches!(it.many, Many::List) {
        change_each(it.term, how)
    } else {
        change(it.term, how)
    };
    // A transformer keeps the type of the field.
    let declared = if it.declared.is_empty() {
        "CHARBUF".to_owned()
    } else {
        it.declared
    };
    Ok(Operand {
        term,
        ty: Ty::Text,
        declared,
        many: it.many,
        may_be_empty: it.may_be_empty,
        no_rhs: false,
        no_transformer: false,
        field: None,
        changed: true,
        may_list: it.may_list,
    })
}

verus! {

/// Whether one of some parts is refused, or is the host's.
spec fn some_part(d: Definitions, within: Text, of: Seq<Expr>, refused: bool) -> bool {
    if refused {
        exists|i: int| 0 <= i < of.len() && part(within, side(d, #[trigger] of[i])) is Refused
    } else {
        exists|i: int| 0 <= i < of.len() && part(within, side(d, #[trigger] of[i])) is Beyond
    }
}

} // verus!

verus! {

/// Each of some sides nests no deeper than the deepest.
proof fn lemma_nested(of: Vec<Expr>, n: nat, i: int)
    requires
        0 <= i < n <= of@.len(),
    ensures
        nesting(of@[i]) <= most_nested(of, n),
    decreases n,
{
    if i < n - 1 {
        lemma_nested(of, (n - 1) as nat, i);
    }
}

/// Each value is that of its side.
proof fn lemma_values_in(d: Definitions, row: Record, of: Vec<Expr>, n: nat)
    requires
        n <= of@.len(),
    ensures
        values_in(d, row, of, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] values_in(d, row, of, n)[i] == value(d, row, of@[i]),
    decreases n,
{
    if n > 0 {
        lemma_values_in(d, row, of, (n - 1) as nat);
    }
}

} // verus!

/// The parts of `concat`, or of the list that `join` takes, each one text.
#[verus_spec(r =>
    ensures
        match r {
            Ok(terms) => terms@.len() == of@.len() && !some_part(*d, within@, of@, true) && !some_part(*d, within@, of@, false)
                && forall|w: World, at: Scope| #[trigger] all_worth(w, terms@, at, values_in(*d, at.row, *of, of@.len())),
            Err(Kind::Refused) => some_part(*d, within@, of@, true),
            Err(Kind::TooDeep) => most_nested(*of, of@.len()) > left,
            Err(_) => !some_part(*d, within@, of@, true) && some_part(*d, within@, of@, false),
        },
    decreases left, 2nat
)]
#[expect(clippy::ptr_arg, reason = "the meaning speaks of the list of the tree")]
fn parts(d: &Definitions, of: &Vec<Expr>, within: &str, left: usize) -> Result<Vec<Term>, Kind> {
    let mut terms: Vec<Term> = Vec::new();
    let mut hosts = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            !hosts ==> terms@.len() == i,
            hosts ==> some_part(*d, within@, of@, false),
            forall|k: int| 0 <= k < i ==> !(part(within@, side(*d, #[trigger] of@[k])) is Refused),
            !hosts ==> forall|k: int| 0 <= k < i ==> !(part(within@, side(*d, #[trigger] of@[k])) is Beyond),
            !hosts ==> forall|w: World, at: Scope, k: int| 0 <= k < i ==> #[trigger] worth(w, terms@[k], at, value(*d, at.row, of@[k])),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        match one_part(d, &of[i], within, left) {
            Ok(term) => {
                if !hosts {
                    terms.push(term);
                }
            }
            Err(Kind::Refused) => {
                proof! { assert(part(within@, side(*d, of@[i as int])) is Refused); }
                return Err(Kind::Refused);
            }
            Err(Kind::TooDeep) => {
                proof! { lemma_nested(*of, of@.len(), i as int); }
                return Err(Kind::TooDeep);
            }
            Err(_) => {
                proof! { assert(part(within@, side(*d, of@[i as int])) is Beyond); }
                hosts = true;
            }
        }
        i += 1;
    }
    if hosts {
        return Err(Kind::ByAnything);
    }
    proof! {
        assert forall|w: World, at: Scope| #[trigger] all_worth(w, terms@, at, values_in(*d, at.row, *of, of@.len())) by {
            lemma_values_in(*d, at.row, *of, of@.len());
            assert forall|k: int| 0 <= k < terms@.len() implies worth(w, #[trigger] terms@[k], at, values_in(*d, at.row, *of, of@.len())[k]) by {
                assert(worth(w, terms@[k], at, value(*d, at.row, of@[k])));
            }
        }
    }
    Ok(terms)
}

/// An argument that is one text.
#[verus_spec(r =>
    ensures
        match r {
            Ok(term) => part(within@, side(*d, *of)) is Known && forall|w: World, at: Scope| #[trigger] worth(w, term, at, value(*d, at.row, *of)),
            Err(Kind::Refused) => part(within@, side(*d, *of)) is Refused,
            Err(Kind::TooDeep) => nesting(*of) > left,
            Err(_) => part(within@, side(*d, *of)) is Beyond,
        },
    decreases left, 1nat
)]
#[expect(clippy::let_and_return, reason = "a ghost argument needs a `let`")]
fn one_part(d: &Definitions, of: &Expr, within: &str, left: usize) -> Result<Term, Kind> {
    let it = match operand(d, of, left) {
        Ok(it) => it,
        Err(cannot) => return Err(cannot.kind),
    };
    proof_with! { Ghost(*d), Ghost(*of) }
    let r = as_part(it, within);
    r
}

/// The separator of `join`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(term) => meaning::separator(side(*d, *of)) is Known && forall|w: World, at: Scope| #[trigger] worth(w, term, at, value(*d, at.row, *of)),
            Err(Kind::Refused) => meaning::separator(side(*d, *of)) is Refused,
            Err(Kind::TooDeep) => nesting(*of) > left,
            Err(_) => meaning::separator(side(*d, *of)) is Beyond,
        },
    decreases left, 1nat
)]
fn separator(d: &Definitions, of: &Expr, left: usize) -> Result<Term, Kind> {
    let it = match operand(d, of, left) {
        Ok(it) => it,
        Err(cannot) => return Err(cannot.kind),
    };
    let changed = it.changed;
    proof_with! { Ghost(*d), Ghost(*of) }
    let term = as_part(it, "concat");
    let term = term?;
    // The NUL that ends it stays between the parts.
    if changed {
        return Err(Kind::ByEvent);
    }
    Ok(term)
}

/// An operand as one text of a `concat`, or of the list that `join` takes.
#[verus_spec(r =>
    with
        Ghost(d): Ghost<Definitions>,
        Ghost(of): Ghost<Expr>,
    requires
        is_operand(it, d, of),
    ensures
        match r {
            Ok(term) => part(within@, side(d, of)) is Known && forall|w: World, at: Scope| #[trigger] worth(w, term, at, value(d, at.row, of)),
            Err(Kind::Refused) => part(within@, side(d, of)) is Refused,
            Err(Kind::TooDeep) => false,
            Err(_) => part(within@, side(d, of)) is Beyond,
        },
)]
fn as_part(it: Operand, within: &str) -> Result<Term, Kind> {
    if it.no_transformer {
        return Err(Kind::Refused);
    }
    match (it.many, it.ty) {
        (Many::One, Ty::Text | Ty::Unknown) => Ok(it.term),
        // `join` splices a list among its parts, and prints a number as its
        // field is shown (some in octal): computable, and not lowered.
        (Many::List, _) | (_, Ty::Number { .. } | Ty::Port) => Err(if within == "join" {
            Kind::ByEvent
        } else {
            Kind::Refused
        }),
        _ => Err(Kind::Refused),
    }
}

/// Why a transformer of several parts is no term.
#[verus_spec(r =>
    ensures
        r.name@ == name@,
        r.kind == if kind is ByEvent { Kind::ByAnything } else { kind },
)]
fn of_parts(name: &str, kind: Kind) -> Cannot {
    match kind {
        Kind::Refused => Cannot::new(name, Why::Closed, kind),
        Kind::TooDeep => Cannot::new(name, Why::Unsupported, kind),
        Kind::ByEvent | Kind::ByAnything => Cannot::new(name, Why::Unsupported, Kind::ByAnything),
    }
}

/// `concat`.
#[verus_spec(r =>
    requires
        of matches Expr::Transformer { name, values, arg: None, .. } && values@.len() >= 2 && transformer_in(name@) == Some(Transformer::Concat),
    ensures
        is_side(r, *d, *of),
        r matches Err(why) ==> (why.kind is TooDeep ==> nesting(*of) > left + 1),
    decreases left, 3nat
)]
fn joined_all(d: &Definitions, of: &Expr, left: usize) -> Result<Operand, Cannot> {
    let Expr::Transformer { values: all, .. } = of else {
        return Err(of_parts("concat", Kind::TooDeep));
    };
    match parts(d, all, "concat", left) {
        Ok(terms) => {
            let r = a_text(concat(terms));
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
                    assert(all_worth(w, terms@, at, values_in(*d, at.row, *all, all@.len())));
                }
            }
            Ok(r)
        }
        Err(kind) => Err(of_parts("concat", kind)),
    }
}

/// `join`.
#[verus_spec(r =>
    requires
        of matches Expr::Transformer { name, values, arg: None, .. } && values@.len() == 2 && transformer_in(name@) == Some(Transformer::Join),
    ensures
        is_side(r, *d, *of),
        r matches Err(why) ==> (why.kind is TooDeep ==> nesting(*of) > left + 1),
    decreases left, 4nat
)]
fn joined_by(d: &Definitions, of: &Expr, left: usize) -> Result<Operand, Cannot> {
    let Expr::Transformer { values: all, .. } = of else {
        return Err(of_parts("join", Kind::TooDeep));
    };
    let by = separator(d, &all[0], left);
    proof! { lemma_nested(*all, all@.len(), 0); }
    if let Err(Kind::Refused | Kind::TooDeep) = by {
        let kind = if matches!(by, Err(Kind::Refused)) {
            Kind::Refused
        } else {
            Kind::TooDeep
        };
        return Err(of_parts("join", kind));
    }
    if matches!(&all[1], Expr::TransformerList(..)) {
        return joined_parts(d, of, by, left);
    }
    joined_list(d, of, by, left)
}

/// `join` of some parts.
#[verus_spec(r =>
    requires
        of matches Expr::Transformer { name, values, arg: None, .. } && values@.len() == 2 && transformer_in(name@) == Some(Transformer::Join) && values@[1] is TransformerList
            && match by {
                Ok(term) => meaning::separator(side(*d, values@[0])) is Known && forall|w: World, at: Scope| #[trigger] worth(w, term, at, value(*d, at.row, values@[0])),
                Err(kind) => !(kind is Refused || kind is TooDeep) && meaning::separator(side(*d, values@[0])) is Beyond,
            },
    ensures
        is_side(r, *d, *of),
        r matches Err(why) ==> (why.kind is TooDeep ==> nesting(*of) > left + 1),
    decreases left, 3nat
)]
fn joined_parts(
    d: &Definitions,
    of: &Expr,
    by: Result<Term, Kind>,
    left: usize,
) -> Result<Operand, Cannot> {
    let Expr::Transformer { values: all, .. } = of else {
        return Err(of_parts("join", Kind::TooDeep));
    };
    let Expr::TransformerList(items, _) = &all[1] else {
        return Err(of_parts("join", Kind::TooDeep));
    };
    proof! { lemma_nested(*all, all@.len(), 1); }
    let terms = match parts(d, items, "join", left) {
        Ok(terms) => terms,
        Err(kind) => return Err(of_parts("join", kind)),
    };
    // Whether a separator that nothing needs has to be there is not said.
    let plain = matches!(&all[0], Expr::Value(..));
    let by = match by {
        Ok(by) if items.len() > 1 || plain => by,
        _ => return Err(of_parts("join", Kind::ByAnything)),
    };
    let r = a_text(with_between(terms, by));
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
            assert(all_worth(w, terms@, at, values_in(*d, at.row, *items, items@.len())));
            assert(worth(w, by, at, value(*d, at.row, all@[0])));
        }
    }
    Ok(r)
}

/// `join` of a list field.
#[verus_spec(r =>
    requires
        of matches Expr::Transformer { name, values, arg: None, .. } && values@.len() == 2 && transformer_in(name@) == Some(Transformer::Join) && !(values@[1] is TransformerList)
            && match by {
                Ok(term) => meaning::separator(side(*d, values@[0])) is Known && forall|w: World, at: Scope| #[trigger] worth(w, term, at, value(*d, at.row, values@[0])),
                Err(kind) => !(kind is Refused || kind is TooDeep) && meaning::separator(side(*d, values@[0])) is Beyond,
            },
    ensures
        is_side(r, *d, *of),
        r matches Err(why) ==> (why.kind is TooDeep ==> nesting(*of) > left + 1),
    decreases left, 2nat
)]
fn joined_list(
    d: &Definitions,
    of: &Expr,
    by: Result<Term, Kind>,
    left: usize,
) -> Result<Operand, Cannot> {
    let Expr::Transformer { values: all, .. } = of else {
        return Err(of_parts("join", Kind::TooDeep));
    };
    proof! { lemma_nested(*all, all@.len(), 1); }
    let list = match taken(d, &all[1], left) {
        Ok(list) => list,
        Err(cannot) => return Err(of_parts("join", cannot.kind)),
    };
    if !matches!(list.many, Many::List) {
        return Err(of_parts("join", Kind::Refused));
    }
    let Ok(by) = by else {
        return Err(of_parts("join", Kind::ByAnything));
    };
    let r = a_text(join(list.term, by));
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, value(*d, at.row, *of)) by {
            assert(worth(w, list.term, at, value(*d, at.row, all@[1])));
            assert(worth(w, by, at, value(*d, at.row, all@[0])));
        }
    }
    Ok(r)
}

#[cfg(test)]
mod tests {
    use super::{Listed, look_up};
    use crate::falco::Definitions;

    fn of(source: &str, name: &str, arg: Option<&str>) -> Listed {
        let d = Definitions {
            source: source.to_owned(),
            ..Definitions::default()
        };
        look_up(&d, name, &arg.map(str::to_owned))
    }

    /// Name, type, list, no right side, no transformer.
    fn row(found: Listed) -> (String, String, bool, bool, bool) {
        match found {
            Listed::Field(row) => (
                row.base,
                row.declared,
                row.list,
                row.no_rhs,
                row.no_transformer,
            ),
            _ => (String::new(), String::new(), false, false, false),
        }
    }

    #[test]
    fn a_field_is_the_row_of_the_table() {
        let text = |base: &str, list, no_rhs, no_transformer| {
            (
                base.to_owned(),
                "CHARBUF".to_owned(),
                list,
                no_rhs,
                no_transformer,
            )
        };
        assert_eq!(
            row(of("syscall", "proc.name", None)),
            text("proc.name", false, false, false)
        );
        assert_eq!(
            row(of("syscall", "proc.aname", Some("2"))),
            text("proc.aname", false, true, true)
        );
        assert_eq!(
            row(of("k8s_audit", "ka.user.groups", None)),
            text("ka.user.groups", true, false, false)
        );
    }

    #[test]
    fn a_field_the_table_lacks_or_refuses_is_said_so() {
        assert!(matches!(of("syscall", "proc.nope", None), Listed::Nowhere));
        assert!(matches!(
            of("syscall", "proc.name", Some("x")),
            Listed::Refused
        ));
        assert!(matches!(of("syscall", "evt.arg", None), Listed::Refused));
        assert!(matches!(of("mine", "x.f", None), Listed::NoTable));
    }
}
