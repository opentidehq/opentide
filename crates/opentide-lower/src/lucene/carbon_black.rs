//! Carbon Black Cloud's process search: its fields, and what is stated of them.
//!
//! No page says which of its fields are cut into words, or how, so what a text
//! finds there is open: the whole value, or a box.
//!
//! Verus: out of scope (rule 4): it reads a tree; `crate::seal` checks what comes
//! out

use opentide_lucene::carbon_black;
use opentide_lucene::reading::{Bit, Bound, Query};

use super::{Lower, boxed, pattern, written};
use crate::esql::value::{Ty, address, stored};
use crate::form::{Op, Predicate, Term};
use crate::index::{Order, Val, equal, ordered, test};
use crate::kuery::literal;
use crate::words::{Case, Wildcards};

impl Lower<'_, '_> {
    pub(super) fn carbon_black(&self, name: &str, query: &Query) -> Predicate {
        let of = Term::field(&stored(name), None);
        let asked = || boxed(":", vec![of.again(), Term::text(&written(query))]);
        if matches!(query, Query::Like(bits) if bits.as_slice() == [Bit::Run]) {
            return Predicate::present(of);
        }
        let Some(field) = carbon_black::field(name).filter(|f| !f.tokenized) else {
            return asked();
        };
        let whole = |text: &str| {
            let digits = text.strip_prefix('-').unwrap_or(text);
            let plain = !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit());
            plain && text.parse::<i64>().is_ok()
        };
        match (field.kind.as_str(), query) {
            (
                "integer",
                Query::Text {
                    text, near: None, ..
                },
            ) if whole(text) => {
                let (is, readings) = literal(text, true, Ty::Long);
                equal(&Val::new(of, Ty::Long), &is, readings)
            }
            ("integer", Query::Range(low, high)) => {
                let ends = [(low, Order::Ge, Order::Gt), (high, Order::Le, Order::Lt)];
                let read = |b: &Bound| b.text.as_deref().is_none_or(whole);
                if !read(low) || !read(high) {
                    return asked();
                }
                let version = self.unknown("words", name);
                let value = Val::new(Term::element("v"), Ty::Long);
                let ends = ends.into_iter().filter_map(|(bound, within, without)| {
                    let order = if bound.within { within } else { without };
                    let (is, readings) = literal(bound.text.as_deref()?, true, Ty::Long);
                    Some(ordered(&value, order, &is, readings, &version))
                });
                let mut ends: Vec<Predicate> = ends.collect();
                let between = match (ends.pop(), ends.is_empty()) {
                    (None, _) => return Predicate::present(of),
                    (Some(only), true) => only,
                    (last, _) => {
                        ends.extend(last);
                        Predicate::all(ends)
                    }
                };
                Predicate::settle(Predicate::some(of, "v", between))
            }
            (
                "boolean",
                Query::Text {
                    text, near: None, ..
                },
            ) if matches!(text.as_str(), "true" | "false") => {
                let (is, readings) = literal(text, true, Ty::Bool);
                equal(&Val::new(of, Ty::Bool), &is, readings)
            }
            (
                "ipv4" | "ipv6",
                Query::Text {
                    text, near: None, ..
                },
            ) if address(text).is_some() => {
                let (is, readings) = literal(text, true, Ty::Ip);
                equal(&Val::new(of, Ty::Ip), &is, readings)
            }
            (
                "string",
                Query::Text {
                    text, near: None, ..
                },
            ) if !text.is_empty() => {
                let texts = slashes(text).iter().map(|t| Term::text(t)).collect();
                let whole = test(of.again(), Op::Eq(Some(Case::Simple.into())), texts);
                Predicate::open(&self.unknown("words", name), whole, asked())
            }
            ("string", Query::Like(bits)) => {
                let like = |slash: &str| {
                    let bits: Vec<Bit> = bits
                        .iter()
                        .map(|bit| match bit {
                            Bit::Is(text) => Bit::Is(text.replace(['/', '\\'], slash)),
                            other => other.clone(),
                        })
                        .collect();
                    pattern(&bits)
                };
                let mut globs = vec![like("\\"), like("/")];
                globs.dedup();
                let globs = globs.iter().map(|g| Term::text(g)).collect();
                let op = Op::Glob(Case::Simple.into(), Wildcards::StarMark);
                let whole = test(of.again(), op, globs);
                Predicate::open(&self.unknown("words", name), whole, asked())
            }
            _ => asked(),
        }
    }
}

/// A text with its slashes one way and the other: the search takes `\` for `/`.
fn slashes(text: &str) -> Vec<String> {
    let mut both = vec![text.replace('/', "\\"), text.replace('\\', "/")];
    both.dedup();
    both
}
