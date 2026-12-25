//! What stands on a side of a comparison: a field of the event, or a
//! transformer of one, with the type libsinsp gives it.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees; `crate::seal` checks
//! what comes out

use opentide_falco::compile::{FieldError, resolve};
use opentide_falco::expr::Expr;

use super::Work;
use crate::form::{Boxed, Term, Why};
use crate::profile::Lowers;
use vstd::prelude::*;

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

impl Many {
    /// Whether the field is compared by code of its own, which reads the first
    /// value of those after a modifier, and no other.
    pub(super) fn ignores_modifiers(self) -> bool {
        matches!(self, Self::Ends | Self::Nets | Self::Ancestors)
    }
}

/// One side of a comparison.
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
}

/// Why a side of a comparison is not a term: the box that stands for the test.
pub(super) struct Cannot(pub Boxed);

impl Cannot {
    pub(super) fn new(name: &str, why: Why) -> Self {
        Self(Boxed::new(name, why, Vec::new()))
    }
}

const ANCESTORS: [&str; 6] = [
    "proc.aname",
    "proc.apid",
    "proc.aexe",
    "proc.aexepath",
    "proc.acmdline",
    "proc.aenv",
];

/// The type of a libsinsp type name.
fn ty(name: &str) -> Ty {
    let number = |signed, bits| Ty::Number { signed, bits };
    match name {
        "BOOL" => Ty::Bool,
        "INT8" => number(true, 8),
        "INT16" => number(true, 16),
        // A real field takes a whole number of 32 bits.
        "INT32" | "DOUBLE" => number(true, 32),
        "INT64" | "FD" | "PID" | "ERRNO" => number(true, 64),
        "UINT8" | "FLAGS8" | "ENUMFLAGS8" | "SIGTYPE" => number(false, 8),
        "UINT16" | "FLAGS16" | "ENUMFLAGS16" | "SYSCALLID" => number(false, 16),
        "UINT32" | "FLAGS32" | "ENUMFLAGS32" | "MODE" | "UID" | "GID" => number(false, 32),
        "UINT64" | "RELTIME" | "ABSTIME" => number(false, 64),
        "PORT" => Ty::Port,
        "IPADDR" | "IPV4ADDR" | "IPV6ADDR" => Ty::Address,
        "IPNET" | "IPV4NET" | "IPV6NET" => Ty::Network,
        "BYTEBUF" => Ty::Bytes,
        "DYN" => Ty::Unknown,
        _ => Ty::Text,
    }
}

impl Work<'_> {
    /// The box a row of the profile says an entry is.
    pub(super) fn row_box(&self, of: &str, name: &str) -> Cannot {
        match self.session.profile.row(of, name).map(|row| &row.lowers) {
            Some(Lowers::Box(signature)) => Cannot(signature.of(name, Vec::new())),
            _ => Cannot::new(name, Why::Unsupported),
        }
    }

    /// A field of the event.
    pub(super) fn field(&self, name: &str, arg: Option<&str>) -> Result<Operand, Cannot> {
        let written = match arg {
            Some(a) => format!("{name}[{a}]"),
            None => name.to_owned(),
        };
        let mut operand = Operand {
            term: Term::field(&written, None),
            ty: Ty::Unknown,
            declared: String::new(),
            many: Many::One,
            may_be_empty: false,
            no_rhs: false,
            no_transformer: false,
            field: Some(written.clone()),
        };
        let source = self.definitions.source.as_str();
        let resolved = match resolve(self.catalog, source, name, arg) {
            Ok(resolved) => resolved,
            // A plugin whose fields nobody listed.
            Err(_) if self.catalog.source(source).is_none() => return Ok(operand),
            Err(FieldError::Unknown) => return Err(Cannot::new(&written, Why::Unresolved)),
            Err(FieldError::Argument(_)) => return Err(Cannot::new(&written, Why::Closed)),
        };
        let base = resolved.field.name.as_str();
        if matches!(base, "evt.around" | "evt.rawarg") {
            return Err(self.row_box("field", base));
        }
        operand.ty = ty(&resolved.ty);
        operand.declared.clone_from(&resolved.ty);
        operand.no_rhs = resolved.field.no_rhs;
        operand.no_transformer = resolved.field.no_transformer;
        if resolved.list {
            operand.many = Many::List;
        }
        if ANCESTORS.contains(&base) {
            match arg {
                None => operand.many = Many::Ancestors,
                // Which ancestors an argument of `proc.aenv` picks is not
                // said.
                Some(_) if base == "proc.aenv" => {
                    return Err(Cannot::new(&written, Why::Unsupported));
                }
                Some(_) => {}
            }
        }
        match base {
            "fd.ip" | "fd.port" | "fd.proto" => operand.many = Many::Ends,
            "fd.net" => operand.many = Many::Nets,
            // A process with no open file has no types, and the field is there.
            "fd.types" if arg.is_none() => operand.may_be_empty = true,
            _ => {}
        }
        Ok(operand)
    }

    /// A field, a constant or a transformer of them.
    pub(super) fn operand(&self, of: &Expr, depth: usize) -> Result<Operand, Cannot> {
        if depth >= super::MAX_NEST {
            return Err(Cannot::new("transformer", Why::Unsupported));
        }
        match of {
            Expr::Field { name, arg, .. } => self.field(name, arg.as_deref()),
            Expr::Value(value, _) => Ok(made(Term::text(value), Ty::Text, Many::One)),
            Expr::Transformer {
                name, values, arg, ..
            } => {
                if arg.is_some() || name == "getopt" {
                    return Err(self.row_box("transformer", "getopt"));
                }
                self.transformer(name, values, depth)
            }
            _ => Err(Cannot::new("transformer", Why::Unsupported)),
        }
    }

    fn argument(&self, of: &Expr, depth: usize) -> Result<Operand, Cannot> {
        let of = self.operand(of, depth + 1)?;
        if of.no_transformer {
            return Err(Cannot::new(
                of.field.as_deref().unwrap_or("transformer"),
                Why::Closed,
            ));
        }
        Ok(of)
    }

    fn transformer(&self, name: &str, values: &[Expr], depth: usize) -> Result<Operand, Cannot> {
        let refused = || Cannot::new(name, Why::Closed);
        match (name, values) {
            ("val", [field @ Expr::Field { .. }]) => self.operand(field, depth + 1),
            ("tolower" | "toupper", [of]) => {
                let of = self.argument(of, depth)?;
                let function = if name == "tolower" { "lower" } else { "upper" };
                let change = |term| Term::call(function, vec![term]).with("case", "ascii");
                of.changed(change).ok_or_else(refused)
            }
            ("basename", [of]) => {
                let of = self.argument(of, depth)?;
                let change = |term| {
                    let split = Term::call("split", vec![term, Term::text("/")]);
                    let last = Term::constant(crate::form::Constant::Int(-1));
                    Term::call("get", vec![split, last])
                };
                of.changed(change).ok_or_else(refused)
            }
            ("len", [Expr::TransformerList(of, _)]) if of.is_empty() => Ok(made(
                Term::constant(crate::form::Constant::Int(0)),
                COUNT,
                Many::One,
            )),
            ("len", [of]) => {
                let of = self.argument(of, depth)?;
                let term = match (of.many, of.ty) {
                    (Many::List, _) => Term::call("size", vec![of.term]),
                    (Many::One, Ty::Text | Ty::Bytes) => {
                        Term::call("length", vec![of.term]).with("unit", "byte")
                    }
                    // The number of its values, or the bytes of its text.
                    (_, Ty::Unknown) => return Err(Cannot::new(name, Why::Unresolved)),
                    _ => return Err(refused()),
                };
                Ok(made(term, COUNT, Many::One))
            }
            ("b64", _) => Err(self.row_box("transformer", "b64")),
            ("concat", parts) if parts.len() >= 2 => {
                let parts = parts
                    .iter()
                    .map(|part| self.text_part("concat", part, depth))
                    .collect::<Result<_, _>>()?;
                Ok(made(Term::call("concat", parts), Ty::Text, Many::One))
            }
            ("join", [separator, Expr::TransformerList(parts, _)]) => {
                if parts.is_empty() {
                    return Ok(made(Term::text(""), Ty::Text, Many::One));
                }
                // `concat` is missing when a part is, as this is.
                let mut all = Vec::with_capacity(parts.len() * 2);
                for part in parts {
                    if !all.is_empty() {
                        all.push(self.text_part("concat", separator, depth)?);
                    }
                    all.push(self.text_part("join", part, depth)?);
                }
                let term = if all.len() == 1 {
                    all.remove(0)
                } else {
                    Term::call("concat", all)
                };
                Ok(made(term, Ty::Text, Many::One))
            }
            ("join", [separator, list]) => {
                let list = self.argument(list, depth)?;
                if list.many != Many::List {
                    return Err(refused());
                }
                let separator = self.text_part("concat", separator, depth)?;
                let term = Term::call("join", vec![list.term, separator]);
                Ok(made(term, Ty::Text, Many::One))
            }
            _ => Err(refused()),
        }
    }

    /// An argument that is one text, of `concat` or of the list `join` takes.
    fn text_part(&self, within: &str, of: &Expr, depth: usize) -> Result<Term, Cannot> {
        let of = self.argument(of, depth)?;
        match (of.many, of.ty) {
            (Many::One, Ty::Text | Ty::Unknown) => Ok(of.term),
            // `join` splices a list among its parts, and prints a number as its
            // field is shown (some in octal): computable, and not lowered.
            (Many::List, _) | (_, Ty::Number { .. } | Ty::Port) if within == "join" => {
                Err(Cannot::new("join", Why::Unsupported))
            }
            _ => Err(Cannot::new("concat", Why::Closed)),
        }
    }
}

/// What `len` gives.
const COUNT: Ty = Ty::Number {
    signed: false,
    bits: 64,
};

fn made(term: Term, ty: Ty, many: Many) -> Operand {
    Operand {
        term,
        ty,
        declared: if ty == COUNT { "UINT64" } else { "CHARBUF" }.to_owned(),
        many,
        may_be_empty: false,
        no_rhs: false,
        no_transformer: false,
        field: None,
    }
}

impl Operand {
    /// A field whose type nobody said.
    pub(super) fn of_no_type(term: Term) -> Self {
        let mut of = made(term, Ty::Unknown, Many::One);
        of.declared.clear();
        of
    }

    /// The same side with a function of one text over each of its values;
    /// `None` where it has no text.
    fn changed(self, change: impl Fn(Term) -> Term) -> Option<Self> {
        if !matches!(self.ty, Ty::Text | Ty::Unknown) {
            return None;
        }
        let (term, many) = match self.many {
            Many::One => (change(self.term), Many::One),
            Many::List => {
                let each = change(Term::element("it"));
                let term = Term::call("list_map", vec![self.term])
                    .with("as", "it")
                    .with("do", each);
                (term, Many::List)
            }
            _ => return None,
        };
        let mut of = made(term, Ty::Text, many);
        // A transformer keeps the type of the field.
        if !self.declared.is_empty() {
            of.declared = self.declared;
        }
        of.may_be_empty = self.may_be_empty;
        Some(of)
    }
}
