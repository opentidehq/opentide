//! `parseJson()`, where the columns that the query reads later are known.
//!
//! It adds a field for each value of an object, by its path. Like the columns
//! of a file they are not in the query, so `wide` collects those it reads.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::esql::value::stored;
use crate::form::{Constant, Op, Predicate, Term};
use crate::words::{Case, Truth};

use super::filter::RAW;
use super::names::Names;
use super::{Flow, Lowerer, wide};
use opentide_cql::reading::Call;

/// The column of the object.
const OBJECT: &str = "$json";

/// The most keys of a path that are looked up: a key may have a `.` too, so a
/// name of so many parts has two to the power of one less readings.
const KEYS: usize = 5;

/// One step of a path into an object.
enum Key {
    /// The value of a map's key.
    Name(String),
    /// The element of an array, from 0: `a[0]`.
    At(i64),
}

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
            Some(field) => field.literal(),
            None => Some(RAW.to_owned()),
        };
        let prefix = match call.get("prefix") {
            Some(prefix) => prefix.literal(),
            None => Some(String::new()),
        };
        let null = match call.literal("handleNull").as_deref() {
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
            call.flag("excludeEmpty", false),
            call.only(&["field", "prefix", "handleNull", "excludeEmpty"]),
        ) else {
            return false;
        };
        self.parses_object(self.stage_key(at));
        let Some(names) = self.file_columns(self.stage_key(at)) else {
            return false;
        };
        let names: Vec<(String, Vec<Vec<Key>>)> = names
            .into_iter()
            .filter_map(|name| {
                let paths = paths(name.strip_prefix(prefix.as_str())?);
                Some((name, paths))
            })
            .collect();
        if names.iter().any(|(_, paths)| paths.is_empty()) {
            return false;
        }

        let read = self.read(&field, &flow.cols, at).0;
        let parsed = Term::call("parse_json", vec![read]).with("on_fail", "missing");
        let parsed = self.at(parsed, at);
        // The fields of an array are `[0].b` and so on, names that are not read here. A
        // column of a list of one would read as its element, so a text stands for it.
        let array = self.is_array(parsed.again(), at);
        let instead = self.at(Term::text("array"), at);
        let object = Term::choose(vec![(array, instead)], Some(parsed));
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
            let old = self.read(name, &flow.cols, at).0;
            // A field of the event that starts with `@` may or may not give
            // way to a key of the object of its name.
            let value = if name.starts_with('@') {
                let mut has: Vec<Predicate> = paths
                    .iter()
                    .map(|path| self.at(Predicate::present(self.value_at(path, at)), at))
                    .collect();
                if !matches!(null, Null::Discard) {
                    has.extend(paths.iter().filter_map(|path| self.key_there(path, at)));
                }
                let has = self.at(Predicate::some_of(has), at);
                let either = self.at(Term::any(&self.profile.unknown("json_at")), at);
                Term::choose(vec![(has, either)], Some(old))
            } else {
                values.push(old);
                Term::call("coalesce", values)
            };
            set.push((stored(name), self.at(value, at)));
        }
        if !set.is_empty() {
            self.node(flow, at, |plan| plan.map(set));
        }
        self.node(flow, at, |plan| plan.without(vec![OBJECT.to_owned()]));
        for (name, _) in &names {
            flow.cols.set(name, name == "@timestamp");
        }
        wide::open(&mut flow.cols.open, self.stage_key(at), Names::new());
        true
    }

    /// The value at a path of the object.
    fn value_at(&self, path: &[Key], at: ByteSpan) -> Term {
        path.iter()
            .fold(self.at(Term::field(OBJECT, None), at), |of, key| {
                let key = match key {
                    Key::Name(name) => Term::text(name),
                    Key::At(index) => Term::constant(Constant::Int(*index)),
                };
                let key = self.at(key, at);
                self.at(Term::call("get", vec![of, key]), at)
            })
    }

    /// Whether a value is an array, one of a single element too: `type_of` takes such a
    /// list for its element, and `to_json` does not.
    fn is_array(&self, value: Term, at: ByteSpan) -> Predicate {
        let json = self.at(Term::call("to_json", vec![value]), at);
        let opens = vec![self.at(Term::text("["), at)];
        let exact = Op::Prefix(Case::Exact.into());
        self.at(Predicate::test(json, exact, opens, Truth::False), at)
    }

    /// The text of the value at a path of the object.
    fn json_text(&self, path: &[Key], null: &Null, no_empty: bool, at: ByteSpan) -> Term {
        let value_at = |path: &[Key]| self.value_at(path, at);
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
        // The elements of an array have names of their own, `a[0].b`. A key is looked up
        // in a map, and an index in an array.
        let on_the_way = (1..=path.len())
            .filter_map(|n| Some((path.get(..n)?, path.get(n))))
            .map(|(above, next)| {
                let list = self.is_array(value_at(above), at);
                if matches!(next, Some(Key::At(_))) {
                    let list = self.at(Predicate::settle(list), at);
                    self.at(Predicate::not(list), at)
                } else {
                    list
                }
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
        // A number with a fraction is written as a JSON text of the same number
        // (functions-parsejson shows `7.0`); `true` and `false` are not said.
        let as_json = self.at(Term::call("to_json", vec![value()]), at);
        cases.push((kind(&["real"]), as_json));
        let unsaid = Term::any(&self.profile.unknown("json_text"));
        cases.push((kind(&["bool"]), self.at(unsaid, at)));
        cases.push((kind(&["map", "list"]), none()));
        // What has no value is a null where its key is there, and else no field at all.
        let gives = match null {
            Null::Keep => Some("null"),
            Null::Empty => Some(""),
            Null::Discard => None,
        };
        if let Some(text) = gives
            && let Some(there) = self.key_there(path, at)
        {
            cases.push((there, self.at(Term::text(text), at)));
        }
        self.at(Term::choose(cases, None), at)
    }

    /// Whether the last key of a path, which has no value, is there with a null: an
    /// object has a member `{"key":null}`, or an array is longer than the index.
    fn key_there(&self, path: &[Key], at: ByteSpan) -> Option<Predicate> {
        let (last, above) = path.split_last()?;
        let above = self.value_at(above, at);
        let there = match last {
            Key::Name(name) => {
                let element = || self.at(Term::element("member"), at);
                let member = self.at(Term::call("to_json", vec![element()]), at);
                let members = self.at(Term::call("entries", vec![above]), at);
                let members = Term::call("list_map", vec![members])
                    .with("as", "member")
                    .with("do", member);
                let members = self.at(members, at);
                let key = self.at(Term::text(name), at);
                let key = self.at(Term::call("to_json", vec![key]), at);
                let parts = vec![
                    self.at(Term::text("{"), at),
                    key,
                    self.at(Term::text(":null}"), at),
                ];
                let null = self.at(Term::call("concat", parts), at);
                let place = self.at(Term::call("index_of", vec![members, null]), at);
                Predicate::present(place)
            }
            Key::At(index) => {
                let size = self.at(Term::call("size", vec![above]), at);
                let index = self.at(Term::constant(Constant::Int(*index)), at);
                Predicate::test(size, Op::Gt, vec![index], Truth::False)
            }
        };
        Some(self.at(there, at))
    }
}

/// The ways to read a name as a path: `a.b` is the key `b` of `a`, or the key
/// `a.b`, and `a[0]` the first element of `a`. None for a name of too many
/// parts, or with a bracket that is no index.
fn paths(name: &str) -> Vec<Vec<Key>> {
    let parts: Option<Vec<(&str, Vec<i64>)>> = name.split('.').map(part).collect();
    let Some(parts) = parts.filter(|p| !name.is_empty() && p.len() <= KEYS) else {
        return Vec::new();
    };
    let joints = parts.len() - 1;
    (0..1_usize << joints)
        .filter_map(|joined| {
            let mut path: Vec<Key> = Vec::new();
            for (i, (key, indices)) in parts.iter().enumerate() {
                if i > 0 && joined & (1 << (i - 1)) != 0 {
                    // Nothing is joined to an element.
                    let Some(Key::Name(last)) = path.last_mut() else {
                        return None;
                    };
                    last.push('.');
                    last.push_str(key);
                } else {
                    path.push(Key::Name((*key).to_owned()));
                }
                path.extend(indices.iter().map(|i| Key::At(*i)));
            }
            Some(path)
        })
        .collect()
}

/// A part of a name: a key, and the indices after it.
fn part(of: &str) -> Option<(&str, Vec<i64>)> {
    let Some((key, mut rest)) = of.split_once('[') else {
        return (!of.contains(']')).then(|| (of, Vec::new()));
    };
    let mut indices = Vec::new();
    loop {
        let (index, after) = rest.split_once(']')?;
        if index.is_empty() || !index.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        indices.push(index.parse().ok()?);
        if after.is_empty() {
            break;
        }
        rest = after.strip_prefix('[')?;
    }
    (!key.is_empty() && !key.contains(']') && indices.len() <= KEYS).then_some((key, indices))
}
