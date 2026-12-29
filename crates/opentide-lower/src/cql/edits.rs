//! The functions that cut, decode and replace the text of a value: `replace()`,
//! `text:substring()`, `text:trim()`, `base64Decode()`, `parseHexString()`,
//! `splitString()` with an `index`, and, as rows, `length()`, `text:length()` and
//! `urlDecode()`.
//!
//! `None` is a call this crate does not lower as written, as in `values`.
//!

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Predicate, Term, Why};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{Case, Dialect, Span, TextUnit, Truth};

use super::expr::Ty;
use super::filter::{regexp, text_test};
use super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::given::lemma_argument;
#[cfg(verus_keep_ghost)]
use super::meaning::texts::{
    base64_given, charset_of, hex_given, length_given, url_given, written_or,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, args_of, field, other};
#[cfg(verus_keep_ghost)]
use opentide_semantics::coded::Coding;
#[cfg(verus_keep_ghost)]
use crate::told::there;
#[cfg(verus_keep_ghost)]
use super::seen::{lemma_field_seen, lemma_seen};
use super::values::Claim;
use super::values::plain_pattern;
use super::{Columns, Lowerer};
use opentide_cql::reading::Call;

mod coded;
mod made;
#[cfg(verus_keep_ghost)]
use made::lemma_length_worth;
#[cfg(verus_keep_ghost)]
use coded::{decoded_as, lemma_coded_worth, lemma_failed_is_none, lemma_url_worth};

/// Whether a text is a word.
#[verus_spec(r => ensures r == (of@ == word@))]
fn same(of: &str, word: &str) -> bool {
    of == word
}

/// The name of the charset that a call writes, `UTF-8` when it writes none, where it is one of
/// those the pages have.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> written_or(args_of(*call), "charset"@, "UTF-8"@) == Some(name@) && charset_of(name@) is Some,
        r is None ==> written_or(args_of(*call), "charset"@, "UTF-8"@) is None || charset_of(written_or(args_of(*call), "charset"@, "UTF-8"@)->0) is None,
)]
fn charset_named(call: &Call) -> Option<String> {
    proof! {
        lemma_argument(call.args@, "charset"@);
        reveal_strlit("UTF-8");
        reveal_strlit("ISO-8859-1");
        reveal_strlit("UTF-16BE");
        reveal_strlit("UTF-16LE");
    }
    let name = match call.get("charset") {
        None => "UTF-8".to_owned(),
        Some(arg) => match arg.literal() {
            Some(name) => name,
            None => return None,
        },
    };
    if same(name.as_str(), "UTF-8")
        || same(name.as_str(), "ISO-8859-1")
        || same(name.as_str(), "UTF-16BE")
        || same(name.as_str(), "UTF-16LE")
    {
        Some(name)
    } else {
        None
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// `urlDecode()` of a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match url_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(super) fn url_decode(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        let (name, hedged) = match named(call, "field") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(&name, cols, written).0;
        proof_decl! { let ghost tested = read; }
        let copy = read.again();
        proof_decl! { let ghost arg_copy = copy; }
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("url_decode", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("plus", "space");
        proof_decl! { let ghost coded = made; }
        let made = term(&self.s, made, call.at);
        proof_decl! { let ghost decoded_term = made; }
        let kept = self.unless_failed(read, made, &boxed, call.at);
        proof_decl! { let ghost (built, other_box) = (kept, boxed); }
        let r = self.hedged(kept, hedged, boxed, cols, call.at);
        proof! {
            assert(given =~= seq![arg_copy]);
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match url_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let f = field(q, name@);
                    assert(arg_copy.formal() == tested.formal());
                    assert(worth(w, tested, s, f));
                    assert(worth(w, arg_copy, s, f));
                    lemma_url_worth(before, coded, arg_copy, w, s, f);
                    let d = decoded_as(Coding::Url, None, true, f);
                    assert(worth(w, decoded_term, s, d));
                    lemma_failed_is_none(f, d, Coding::Url, None, true);
                    assert(worth(w, built, s, if there(f) && !there(d) { v0 } else { d }));
                }
            }
        }
        r
    }

    /// `base64Decode()` and `parseHexString()` of a field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match (if hex { hex_given(q, args_of(*call)) } else { base64_given(q, args_of(*call)) }) {
                        Some(v) => v,
                        None => v0,
                    }),
    )]
    pub(super) fn coded(&self, call: &Call, cols: &Columns, boxed: Term, hex: bool) -> Term {
        let (name, hedged) = match named(call, "field") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let Some(charset) = charset_named(call) else {
            return boxed;
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(&name, cols, written).0;
        proof_decl! { let ghost tested = read; }
        let copy = read.again();
        proof_decl! { let ghost arg_copy = copy; }
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        proof_decl! { let ghost coding = if hex { Coding::Hex } else { Coding::Base64 }; }
        let first = Term::call(if hex { "hex_decode" } else { "base64_decode" }, args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("charset", charset.as_str());
        proof_decl! { let ghost coded = made; }
        let made = term(&self.s, made, call.at);
        proof_decl! { let ghost decoded_term = made; }
        let kept = self.unless_failed(read, made, &boxed, call.at);
        proof_decl! { let ghost (built, other_box) = (kept, boxed); }
        let r = self.hedged(kept, hedged, boxed, cols, call.at);
        proof! {
            assert(given =~= seq![arg_copy]);
            reveal_strlit("hex_decode");
            reveal_strlit("base64_decode");
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match (if hex { hex_given(q, args_of(*call)) } else { base64_given(q, args_of(*call)) }) {
                        Some(v) => v,
                        None => v0,
                    }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let f = field(q, name@);
                    let ch = charset_of(charset@)->0;
                    assert(arg_copy.formal() == tested.formal());
                    assert(worth(w, tested, s, f));
                    assert(worth(w, arg_copy, s, f));
                    lemma_coded_worth(before, coded, arg_copy, coding, charset@, ch, w, s, f);
                    let d = decoded_as(coding, Some(ch), false, f);
                    assert(worth(w, decoded_term, s, d));
                    lemma_failed_is_none(f, d, coding, Some(ch), false);
                    assert(worth(w, built, s, if there(f) && !there(d) { v0 } else { d }));
                }
            }
        }
        r
    }

    /// `length()` of a field, in UTF-16 units.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match length_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(super) fn length(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        let (name, hedged) = match named(call, "field") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(&name, cols, written).0;
        proof_decl! { let ghost tested = read; }
        let args = vec![read];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("length", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", TextUnit::Utf16);
        proof_decl! { let ghost counted = made; }
        let made = term(&self.s, made, call.at);
        proof_decl! { let ghost (built, other_box) = (made, boxed); }
        let r = self.hedged(made, hedged, boxed, cols, call.at);
        proof! {
            assert(given =~= seq![tested]);
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match length_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && super::meaning::other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let f = super::meaning::field(q, name@);
                    assert(worth(w, tested, s, f));
                    lemma_length_worth(before, counted, tested, TextUnit::Utf16, w, s, f);
                    assert(worth(w, built, s, super::meaning::texts::utf16_length(f)));
                }
            }
        }
        r
    }
}

impl Lowerer<'_> {
    /// The value of a call of the functions of this module. [`Claim::Other`] is a call that
    /// is not of them, `Mine(None)` one that is and is not lowered as written.
    pub(super) fn edited(&mut self, call: &Call, cols: &Columns) -> Claim {
        let made = match call.name.as_str() {
            "length" => {
                if !call.only(&["field", "as"]) {
                    return Claim::Mine(None);
                }
                let boxed = self.box_of(call, cols);
                let counted = self.length(call, cols, boxed);
                return Claim::Mine(Some((self.at(counted, call.at), Ty::Num)));
            }
            "text:length" | "urlDecode" if self.by_row(call) => {
                return Claim::Mine(self.row_value(call, cols));
            }
            "replace" => self.replace(call, cols),
            "base64Decode" => self.decode(call, cols, "base64_decode"),
            "parseHexString" => self.decode(call, cols, "hex_decode"),
            "text:substring" => self.substring(call, cols),
            "text:trim" => self.trim(call, cols),
            "splitString" => self.split_part(call, cols),
            _ => return Claim::Other,
        };
        Claim::Mine(self.placed(made, call))
    }

    /// The box of a call, for where its value is not said.
    fn box_of(&mut self, call: &Call, cols: &Columns) -> Term {
        let of = self.signature_box(call, Why::Unsupported, cols);
        self.at(Term::boxed(of), call.at)
    }

    fn replace(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "regex", "replacement", "with", "flags", "as"]) {
            return None;
        }
        let pattern = call.literal("regex")?;
        let flags = match call.get("flags") {
            Some(flags) => flags.literal()?,
            None => "m".to_owned(),
        };
        let re = regexp(&pattern, &flags)?;
        let mut new = match call.get("replacement").or_else(|| call.get("with")) {
            Some(with) => with.literal()?,
            None => String::new(),
        };
        for (name, number) in &re.groups {
            new = new.replace(&format!("${{{name}}}"), &format!("${number}"));
        }
        let field = match call.get("field") {
            Some(field) => field.literal()?,
            None => super::filter::RAW.to_owned(),
        };
        let read = self.read(&field, cols, call.at).0;
        let what = self.at(Term::text(&re.pattern), call.at);
        let new = self.at(Term::text(&new), call.at);
        let term = Term::call("replace", vec![read, what, new])
            .with("dialect", "java")
            .with("case", self.case(re.insensitive, "regex_case"));
        let term = if re.flags.is_empty() {
            term
        } else {
            term.with("flags", re.flags)
        };
        Some((term, Ty::Str))
    }

    fn decode(&mut self, call: &Call, cols: &Columns, function: &str) -> Option<(Term, Ty)> {
        if !call.only(&["field", "charset", "as"]) {
            return None;
        }
        let value = self.input(call, cols, "field")?;
        let charset = match call.get("charset") {
            Some(charset) => charset.literal()?,
            None => "UTF-8".to_owned(),
        };
        // Those a module has: another is left to a box.
        if !matches!(
            charset.as_str(),
            "UTF-8" | "UTF-16LE" | "UTF-16BE" | "ISO-8859-1"
        ) {
            return None;
        }
        let term = Term::call(function, vec![value]).with("charset", charset.as_str());
        Some((term, Ty::Str))
    }

    /// `text:substring()` between two written places.
    fn substring(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["string", "begin", "end", "as"]) {
            return None;
        }
        let place = |of: &str, or: i64| match call.get(of) {
            Some(a) => a.literal()?.parse::<i64>().ok().filter(|n| *n >= 0),
            None => Some(or),
        };
        let begin = place("begin", 0)?;
        let end = place("end", i64::from(i32::MAX))?;
        let count = end.checked_sub(begin).filter(|n| *n >= 0)?;
        let value = self.input(call, cols, "string")?;
        let num = |of: &Self, n: i64| of.at(Term::constant(Constant::Int(n)), call.at);
        let (start, count) = (num(self, begin), num(self, count));
        let part = Term::call("substring", vec![value, start, count]).with("unit", "utf16");
        if begin == 0 {
            return Some((part, Ty::Str));
        }
        // A start past the end is invalid, and then no field is added.
        let value = self.input(call, cols, "string")?;
        let length = self.at(
            Term::call("length", vec![value]).with("unit", "utf16"),
            call.at,
        );
        let start = num(self, begin);
        let long = Predicate::test(length, Op::Ge, vec![start], Truth::False);
        let long = self.at(long, call.at);
        let part = self.at(part, call.at);
        Some((Term::choose(vec![(long, part)], None), Ty::Str))
    }

    fn trim(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "mode", "as"]) {
            return None;
        }
        let value = self.input(call, cols, "field")?;
        let mode = match call.get("mode") {
            Some(mode) => mode.literal()?.to_ascii_lowercase(),
            None => "both".to_owned(),
        };
        let side = match mode.as_str() {
            "both" => "both",
            "start" => "start",
            "end" => "end",
            _ => return None,
        };
        Some((Term::call("trim", vec![value]).with("side", side), Ty::Str))
    }

    /// `splitString()` with an `index`.
    fn split_part(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "by", "index", "as"]) {
            return None;
        }
        let by = plain_pattern(&call.literal("by")?)?;
        let index: i64 = call.literal("index")?.parse().ok()?;
        let field = match call.get("field") {
            Some(field) => field.literal()?,
            None => super::filter::RAW.to_owned(),
        };
        let read = self.read(&field, cols, call.at).0;
        let by = self.at(Term::text(&by), call.at);
        let parts = self.at(Term::call("split", vec![read, by]), call.at);
        let index = self.at(Term::constant(Constant::Int(index)), call.at);
        Some((Term::call("get", vec![parts, index]), Ty::Str))
    }

    pub(super) fn matches(&self, value: Term, pattern: &str, at: ByteSpan) -> Predicate {
        let test = text_test(
            value,
            Op::Regex(Case::Exact.into(), Dialect::Java, "", Span::Part),
            vec![self.at(Term::text(pattern), at)],
            Truth::False,
        );
        self.at(test, at)
    }
}
