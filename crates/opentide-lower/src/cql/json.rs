//! `parseJson()`, where the columns that the query reads later are known.
//!
//! It adds a field for each value of an object, by its path. Like the columns
//! of a file they are not in the query, so `wide` collects those it reads.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use std::collections::BTreeSet;

use opentide_core::ByteSpan;

use crate::form::{Constant, Op, Predicate, Term};
use crate::words::{Case, Truth};

use super::args::Call;
use super::filter::RAW;
use super::{Flow, Lowerer};

/// The column of the object.
const OBJECT: &str = "$json";

/// The most keys of a path that are looked up: a key may have a `.` too, so a
/// name of so many parts has two to the power of one less readings.
const KEYS: usize = 5;

/// What a `null` gives.
enum Null {
    /// The text `null`.
    Keep,
    /// An empty text.
    Empty,
    /// Nothing.
    Discard,
}

impl Lowerer<'_> {
    pub(super) fn parse_json(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.json_parsed(call, flow, at) {
            self.box_call(call, flow, at);
        }
    }

    fn json_parsed(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let field = match call.get("field") {
            Some(field) => field.literal(self.query),
            None => Some(RAW.to_owned()),
        };
        let prefix = match call.get("prefix") {
            Some(prefix) => prefix.literal(self.query),
            None => Some(String::new()),
        };
        let null = match call.literal(self.query, "handleNull").as_deref() {
            None if call.get("handleNull").is_none() => Some(Null::Keep),
            Some("keep") => Some(Null::Keep),
            Some("empty") => Some(Null::Empty),
            Some("discard") => Some(Null::Discard),
            _ => None,
        };
        let (Some(field), Some(prefix), Some(null), Some(no_empty), true) = (
            field,
            prefix,
            null,
            call.flag(self.query, "excludeEmpty", false),
            call.only(&["field", "prefix", "handleNull", "excludeEmpty"]),
        ) else {
            return false;
        };
        let Some(names) = self.file_columns(at.start) else {
            return false;
        };
        let names: Vec<(String, Vec<Vec<String>>)> = names
            .into_iter()
            .filter_map(|name| {
                let paths = paths(name.strip_prefix(prefix.as_str())?);
                Some((name, paths))
            })
            .collect();
        if names
            .iter()
            .any(|(name, paths)| name.starts_with('@') || paths.is_empty())
        {
            return false;
        }

        let read = self.read(&field, &flow.cols, at).0;
        let object = Term::call("parse_json", vec![read]).with("on_fail", "missing");
        let object = self.at(object, at);
        self.node(flow, at, |plan| plan.map(vec![(OBJECT.to_owned(), object)]));
        // What is not JSON may drop the event.
        let read = self.at(Term::field(OBJECT, None), at);
        let there = self.at(Predicate::present(read), at);
        let any = self.at(Predicate::literal(Truth::True), at);
        let passes = Predicate::open(&self.profile.unknown("json_invalid"), any, there);
        let passes = self.at(passes, at);
        self.node(flow, at, |plan| plan.filter(passes));
        let mut set = Vec::new();
        for (name, paths) in &names {
            let mut values: Vec<Term> = paths
                .iter()
                .map(|path| self.json_text(path, &null, no_empty, at))
                .collect();
            values.push(self.read(name, &flow.cols, at).0);
            let value = Term::call("coalesce", values);
            set.push((name.clone(), self.at(value, at)));
        }
        if !set.is_empty() {
            self.node(flow, at, |plan| plan.map(set));
        }
        self.node(flow, at, |plan| plan.without(vec![OBJECT.to_owned()]));
        for (name, _) in &names {
            flow.cols.set(name, false);
        }
        flow.cols.open.insert(at.start, BTreeSet::new());
        true
    }

    /// The text of the value at a path of the object.
    fn json_text(&self, path: &[String], null: &Null, no_empty: bool, at: ByteSpan) -> Term {
        let value_at = |path: &[String]| {
            path.iter()
                .fold(self.at(Term::field(OBJECT, None), at), |of, key| {
                    let key = self.at(Term::text(key), at);
                    self.at(Term::call("get", vec![of, key]), at)
                })
        };
        let value = || value_at(path);
        let text = || self.at(Term::call("cast", vec![value()]).with("to", "string"), at);
        let is = |value: Term, names: &[&str]| {
            let kind = self.at(Term::call("type_of", vec![value]), at);
            let names = names.iter().map(|n| self.at(Term::text(n), at)).collect();
            self.at(Predicate::test(kind, Op::Eq(None), names, Truth::False), at)
        };
        let kind = |names: &[&str]| is(value(), names);
        let none = || self.at(Term::constant(Constant::Missing), at);
        let mut cases = Vec::new();
        // The elements of an array have names of their own, `a[0].b`. `type_of`
        // takes a list of one value for that value, and `to_json` does not.
        let on_the_way = (0..=path.len())
            .filter_map(|n| path.get(..n))
            .map(|above| {
                let json = self.at(Term::call("to_json", vec![value_at(above)]), at);
                let opens = vec![self.at(Term::text("["), at)];
                let exact = Op::Prefix(Case::Exact.into());
                self.at(Predicate::test(json, exact, opens, Truth::False), at)
            })
            .collect();
        let list = self.at(Predicate::some_of(on_the_way), at);
        cases.push((list, none()));
        if no_empty {
            let empty = self.at(Term::text(""), at);
            let blank = Predicate::test(value(), Op::Eq(None), vec![empty], Truth::False);
            cases.push((self.at(blank, at), none()));
        }
        cases.push((kind(&["string", "int"]), text()));
        let unsaid = Term::any(&self.profile.unknown("json_text"));
        cases.push((kind(&["real", "bool"]), self.at(unsaid, at)));
        cases.push((kind(&["map", "list"]), none()));
        // A module does not tell a null from a key that is not there.
        let gives = match null {
            Null::Keep => Some("null"),
            Null::Empty => Some(""),
            Null::Discard => None,
        };
        let otherwise = gives.map(|text| {
            let text = self.at(Term::text(text), at);
            let unknown = self.profile.unknown("json_null");
            self.at(Term::open(&unknown, none(), text), at)
        });
        self.at(Term::choose(cases, otherwise), at)
    }
}

/// The ways to read a name as a path: `a.b` is the key `b` of `a`, or the key
/// `a.b`. None for a name of too many parts.
fn paths(name: &str) -> Vec<Vec<String>> {
    let parts: Vec<&str> = name.split('.').collect();
    if name.is_empty() || parts.len() > KEYS {
        return Vec::new();
    }
    let joints = parts.len() - 1;
    (0..1_usize << joints)
        .map(|joined| {
            let mut path: Vec<String> = Vec::new();
            for (i, part) in parts.iter().enumerate() {
                match path.last_mut() {
                    Some(last) if joined & (1 << (i - 1)) != 0 => {
                        last.push('.');
                        last.push_str(part);
                    }
                    _ => path.push((*part).to_owned()),
                }
            }
            path
        })
        .collect()
}
