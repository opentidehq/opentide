//! Where the parts of a part are written: the JSON value that each part is
//! read from, so that a problem deep in a plan is placed at its own part.

use vstd::prelude::*;

use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{holds, lemma_holds_places, starts_at};
use crate::shape::find;
#[cfg(verus_keep_ghost)]
use crate::shape::{lemma_inside, sound};

/// The values found so far, each a part of one value, the root.
#[verus_verify]
struct Held<'a> {
    all: Vec<&'a Json>,
}

verus! {

/// Whether each of some values is one a module can hold, and is held by the
/// root.
pub(crate) open spec fn all_held(root: Json, of: Seq<&Json>) -> bool {
    forall|k: int|
        0 <= k < of.len() ==> sound(*#[trigger] of[k]) && holds(root, *of[k])
}

/// A value of a list or a member of an object is held as the whole is.
proof fn lemma_child(root: Json, j: Json, i: int)
    requires
        sound(j),
        holds(root, j),
    ensures
        j.kind matches Kind::List(of) ==> 0 <= i < of@.len() ==> sound(of@[i]) && holds(
            root,
            of@[i],
        ),
        j.kind matches Kind::Object(of) ==> 0 <= i < of@.len() ==> sound(of@[i].1) && holds(
            root,
            of@[i].1,
        ),
{
    lemma_inside(j);
    lemma_holds_places(j, i);
}

} // verus!

/// A function that adds values of `$j` to a list, all of them held by the root.
macro_rules! finds {
    ($(#[$doc:meta])* $name:ident($root:ident, $all:ident, $j:ident $(, $x:ident: $xt:ty)*) $body:block) => {
        $(#[$doc])*
        #[verus_spec(
            with Ghost($root): Ghost<Json>
            requires
                sound(*$j),
                holds($root, *$j),
                all_held($root, old($all).all@),
            ensures
                all_held($root, final($all).all@),
        )]
        fn $name<'a>($all: &mut Held<'a>, $j: &'a Json $(, $x: $xt)*) $body
    };
}

finds! {
    /// The value itself.
    this(root, all, j) {
        all.all.push(j);
    }
}

finds! {
    /// The value under a key.
    under(root, all, j, key: &str) {
        if let Some(v) = find(j, key) {
            proof_with! { Ghost(root) }
            this(all, v);
        }
    }
}

/// The value at a place of a list.
#[verus_spec(r =>
    with Ghost(root): Ghost<Json>
    requires
        sound(*j),
        holds(root, *j),
    ensures
        r matches Some(v) ==> sound(*v) && holds(root, *v),
)]
fn item(j: &Json, i: usize) -> Option<&Json> {
    proof! { lemma_child(root, *j, i as int); }
    match &j.kind {
        Kind::List(of) if i < of.len() => Some(&of[i]),
        _ => None,
    }
}

/// How many values a list has; none for what is no list.
#[verus_spec]
fn count(j: &Json) -> usize {
    match &j.kind {
        Kind::List(of) => of.len(),
        _ => 0,
    }
}

/// A function that does the same with each value of the list `$j`.
macro_rules! each {
    ($(#[$doc:meta])* $name:ident($root:ident, $all:ident, $one:ident) $body:block) => {
        finds! {
            $(#[$doc])*
            $name($root, $all, j) {
                let many = count(j);
                let mut i: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= many,
                        sound(*j),
                        holds($root, *j),
                        all_held($root, $all.all@),
                    decreases many - i,
                ))]
                while i < many {
                    proof_with! { Ghost($root) }
                    let next = item(j, i);
                    if let Some($one) = next $body
                    i += 1;
                }
            }
        }
    };
}

each! {
    /// Each value of a list.
    values(root, all, v) {
        proof_with! { Ghost(root) }
        this(all, v);
    }
}
each! {
    /// The second of each pair of a list: the term of each `[name, term]`.
    seconds(root, all, v) {
        proof_with! { Ghost(root) }
        let second = item(v, 1);
        if let Some(second) = second {
            proof_with! { Ghost(root) }
            this(all, second);
        }
    }
}
each! {
    /// Both of each pair of a list.
    both(root, all, v) {
        proof_with! { Ghost(root) }
        values(all, v);
    }
}
each! {
    /// The `by` of each key of an order.
    keys(root, all, v) {
        proof_with! { Ghost(root) }
        under(all, v, "by");
    }
}
each! {
    /// The keys of each order of a list: the candidates of an open one.
    orders(root, all, v) {
        proof_with! { Ghost(root) }
        keys(all, v);
    }
}
each! {
    /// What each aggregate is of, its `where` and its order.
    aggregates(root, all, v) {
        proof_with! { Ghost(root) }
        under(all, v, "of");
        proof_with! { Ghost(root) }
        under(all, v, "where");
        if let Some(by) = find(v, "order") {
            proof_with! { Ghost(root) }
            order(all, by);
        }
    }
}
each! {
    /// The `when` and the `set` of each step of a `scan`.
    updates(root, all, v) {
        proof_with! { Ghost(root) }
        under(all, v, "when");
        if let Some(set) = find(v, "set") {
            proof_with! { Ghost(root) }
            seconds(all, set);
        }
    }
}
each! {
    /// The terms among the arguments of a box: not the whole row.
    arguments(root, all, v) {
        if !is_row(v) {
            if count(v) == 0 {
                proof_with! { Ghost(root) }
                this(all, v);
            } else {
                proof_with! { Ghost(root) }
                let term = item(v, 1);
                if let Some(term) = term {
                    proof_with! { Ghost(root) }
                    this(all, term);
                }
            }
        }
    }
}

/// Whether an argument is `{"row": true}`, the whole row.
#[verus_spec(
    requires
        sound(*j),
)]
fn is_row(j: &Json) -> bool {
    let one = match &j.kind {
        Kind::Object(of) => of.len() == 1,
        _ => false,
    };
    match find(j, "row") {
        Some(v) => one && matches!(v.kind, Kind::Bool(true)),
        None => false,
    }
}

/// A function that does something with the value under a key.
macro_rules! keyed {
    ($(#[$doc:meta])* $name:ident, $read:ident) => {
        finds! {
            $(#[$doc])*
            $name(root, all, j, key: &str) {
                if let Some(v) = find(j, key) {
                    proof_with! { Ghost(root) }
                    $read(all, v);
                }
            }
        }
    };
}

keyed!(
    /// Each value of the list under a key.
    values_under, values
);
keyed!(
    /// The second of each pair under a key.
    seconds_under, seconds
);
keyed!(
    /// The order under a key.
    order_under, order
);

finds! {
    /// The keys of an order, of each candidate where it is open.
    order(root, all, j) {
        if let Some(open) = find(j, "open") {
            proof_with! { Ghost(root) }
            orders(all, open);
        } else {
            proof_with! { Ghost(root) }
            keys(all, j);
        }
    }
}

finds! {
    /// The arguments of a box, and what always holds of its answer.
    boxed(root, all, j) {
        if let Some(args) = find(j, "args") {
            proof_with! { Ghost(root) }
            arguments(all, args);
        }
        proof_with! { Ghost(root) }
        under(all, j, "holds");
    }
}

/// Whether a value is this text.
#[verus_spec]
fn is_word(j: &Json, word: &str) -> bool {
    match &j.kind {
        Kind::Str(s) => s.as_str() == word,
        _ => false,
    }
}

finds! {
    /// The parts of a node that reads no rows of a partition, and is over one
    /// plan at most.
    simple(root, all, j, node: &Json) {
        if is_word(node, "source") || is_word(node, "alerts") {
            if let Some(window) = find(j, "window") {
                proof_with! { Ghost(root) }
                under(all, window, "from");
                proof_with! { Ghost(root) }
                under(all, window, "to");
            }
        } else if is_word(node, "values") {
            if let Some(rows) = find(j, "rows") {
                proof_with! { Ghost(root) }
                both(all, rows);
            }
        } else if is_word(node, "filter") {
            proof_with! { Ghost(root) }
            under(all, j, "input");
            proof_with! { Ghost(root) }
            under(all, j, "where");
        } else if is_word(node, "map") {
            proof_with! { Ghost(root) }
            under(all, j, "input");
            proof_with! { Ghost(root) }
            seconds_under(all, j, "set");
        } else if is_word(node, "expand") || is_word(node, "write") {
            proof_with! { Ghost(root) }
            under(all, j, "input");
        } else if is_word(node, "hop") {
            proof_with! { Ghost(root) }
            under(all, j, "input");
            proof_with! { Ghost(root) }
            under(all, j, "time");
            proof_with! { Ghost(root) }
            under(all, j, "origin");
        } else if is_word(node, "fill") {
            proof_with! { Ghost(root) }
            under(all, j, "input");
            proof_with! { Ghost(root) }
            under(all, j, "from");
            proof_with! { Ghost(root) }
            under(all, j, "to");
            proof_with! { Ghost(root) }
            seconds_under(all, j, "set");
        }
    }
}

finds! {
    /// The parts of a node that parts its rows by keys.
    parted(root, all, j, node: &Json) {
        proof_with! { Ghost(root) }
        under(all, j, "input");
        if is_word(node, "group") {
            proof_with! { Ghost(root) }
            seconds_under(all, j, "keys");
            if let Some(of) = find(j, "aggs") {
                proof_with! { Ghost(root) }
                aggregates(all, of);
            }
        } else if is_word(node, "keep") {
            proof_with! { Ghost(root) }
            values_under(all, j, "per");
            proof_with! { Ghost(root) }
            order_under(all, j, "order");
        } else {
            proof_with! { Ghost(root) }
            values_under(all, j, "partition");
            proof_with! { Ghost(root) }
            order_under(all, j, "order");
            if is_word(node, "window") {
                proof_with! { Ghost(root) }
                window(all, j);
            } else if is_word(node, "session") {
                proof_with! { Ghost(root) }
                under(all, j, "time");
                proof_with! { Ghost(root) }
                under(all, j, "starts");
                proof_with! { Ghost(root) }
                under(all, j, "ends");
            } else {
                proof_with! { Ghost(root) }
                seconds_under(all, j, "state");
                if let Some(steps) = find(j, "steps") {
                    proof_with! { Ghost(root) }
                    updates(all, steps);
                }
                proof_with! { Ghost(root) }
                under(all, j, "emit");
            }
        }
    }
}

finds! {
    /// The frame, the resets and the aggregates of a window.
    window(root, all, j) {
        if let Some(frame) = find(j, "frame") {
            if find(frame, "span").is_some() {
                proof_with! { Ghost(root) }
                under(all, frame, "of");
            }
        }
        if let Some(reset) = find(j, "reset") {
            proof_with! { Ghost(root) }
            under(all, reset, "before");
            proof_with! { Ghost(root) }
            under(all, reset, "after");
        }
        if let Some(of) = find(j, "aggs") {
            proof_with! { Ghost(root) }
            aggregates(all, of);
        }
    }
}

finds! {
    /// The parts of a node over several plans, or steps.
    several(root, all, j, node: &Json) {
        if is_word(node, "union") {
            proof_with! { Ghost(root) }
            values_under(all, j, "inputs");
        } else if is_word(node, "join") {
            proof_with! { Ghost(root) }
            under(all, j, "left");
            proof_with! { Ghost(root) }
            under(all, j, "right");
            if let Some(on) = find(j, "on") {
                proof_with! { Ghost(root) }
                both(all, on);
            }
            proof_with! { Ghost(root) }
            under(all, j, "where");
        } else if is_word(node, "sequence") {
            proof_with! { Ghost(root) }
            values_under(all, j, "steps");
            proof_with! { Ghost(root) }
            order_under(all, j, "order");
            if let Some(until) = find(j, "until") {
                proof_with! { Ghost(root) }
                under(all, until, "input");
                proof_with! { Ghost(root) }
                values_under(all, until, "by");
            }
        } else if is_word(node, "path") {
            proof_with! { Ghost(root) }
            under(all, j, "link");
            proof_with! { Ghost(root) }
            under(all, j, "from");
            proof_with! { Ghost(root) }
            under(all, j, "to");
            proof_with! { Ghost(root) }
            under(all, j, "time");
            proof_with! { Ghost(root) }
            under(all, j, "start");
            proof_with! { Ghost(root) }
            under(all, j, "end");
        } else if is_word(node, "apply") {
            proof_with! { Ghost(root) }
            under(all, j, "input");
            proof_with! { Ghost(root) }
            under(all, j, "plan");
            proof_with! { Ghost(root) }
            seconds_under(all, j, "params");
        } else if is_word(node, "box") {
            proof_with! { Ghost(root) }
            values_under(all, j, "inputs");
            proof_with! { Ghost(root) }
            boxed(all, j);
        }
    }
}

finds! {
    /// The parts of a plan node, by its name.
    plan(root, all, j, node: &Json) {
        if is_word(node, "group") || is_word(node, "window") || is_word(node, "session")
            || is_word(node, "scan") || is_word(node, "keep")
        {
            proof_with! { Ghost(root) }
            parted(all, j, node);
        } else if is_word(node, "union") || is_word(node, "join") || is_word(node, "sequence")
            || is_word(node, "path") || is_word(node, "apply") || is_word(node, "box")
        {
            proof_with! { Ghost(root) }
            several(all, j, node);
        } else {
            proof_with! { Ghost(root) }
            simple(all, j, node);
        }
    }
}

finds! {
    /// The arguments of a call, and the parts of its function.
    called(root, all, j, name: &Json) {
        proof_with! { Ghost(root) }
        values_under(all, j, "args");
        if is_word(name, "list_map") {
            proof_with! { Ghost(root) }
            under(all, j, "do");
        } else if is_word(name, "list_filter") {
            proof_with! { Ghost(root) }
            under(all, j, "where");
        } else if is_word(name, "bin") {
            proof_with! { Ghost(root) }
            under(all, j, "origin");
        }
    }
}

finds! {
    /// The parts of a term: which key is there says what it is. What is none of
    /// these is read as a predicate.
    term(root, all, j) {
        if find(j, "field").is_some() || find(j, "const").is_some() {
        } else if let Some(name) = find(j, "call") {
            proof_with! { Ghost(root) }
            called(all, j, name);
        } else if let Some(cases) = find(j, "choose") {
            proof_with! { Ghost(root) }
            both(all, cases);
            proof_with! { Ghost(root) }
            under(all, j, "else");
        } else if find(j, "bool").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "bool");
        } else if find(j, "scalar").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "scalar");
            proof_with! { Ghost(root) }
            seconds_under(all, j, "params");
        } else if find(j, "box").is_some() {
            proof_with! { Ghost(root) }
            boxed(all, j);
        } else {
            proof_with! { Ghost(root) }
            predicate(all, j);
        }
    }
}

finds! {
    /// The parts of a predicate, or of an open value.
    predicate(root, all, j) {
        if find(j, "all").is_some() {
            proof_with! { Ghost(root) }
            values_under(all, j, "all");
        } else if find(j, "any").is_some() {
            proof_with! { Ghost(root) }
            values_under(all, j, "any");
        } else if find(j, "not").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "not");
        } else if find(j, "settle").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "settle");
        } else if find(j, "lit").is_some() {
        } else if find(j, "present").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "present");
        } else if find(j, "truth").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "truth");
        } else if find(j, "some").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "some");
            proof_with! { Ghost(root) }
            under(all, j, "where");
        } else if find(j, "every").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "every");
            proof_with! { Ghost(root) }
            under(all, j, "where");
        } else if find(j, "test").is_some() {
            proof_with! { Ghost(root) }
            under(all, j, "test");
            proof_with! { Ghost(root) }
            values_under(all, j, "values");
        } else {
            // `any` in place of the candidates is no list, and gives none.
            proof_with! { Ghost(root) }
            values_under(all, j, "open");
        }
    }
}

/// The JSON value of each part of the part that a value writes, in the order of
/// [`parts`](crate::parts).
///
/// The contract says only that each is held by the value. That they are the
/// right ones, in that order, is checked by the test
/// `each_part_is_read_from_the_value_found_for_it`.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        all_held(*j, r@),
)]
pub(crate) fn own_json(j: &Json) -> Vec<&Json> {
    let mut all = Held { all: Vec::new() };
    if let Some(node) = find(j, "node") {
        proof_with! { Ghost(*j) }
        plan(&mut all, j, node);
    } else if find(j, "input").is_some() {
        // A step of a sequence.
        proof_with! { Ghost(*j) }
        under(&mut all, j, "input");
        proof_with! { Ghost(*j) }
        values_under(&mut all, j, "by");
        proof_with! { Ghost(*j) }
        under(&mut all, j, "where");
    } else {
        proof_with! { Ghost(*j) }
        term(&mut all, j);
    }
    all.all
}

finds! {
    /// The terms of the alert level, in the order of
    /// [`parts_of_alert`](crate::parts_of_alert).
    alert_terms(root, all, j) {
        proof_with! { Ghost(root) }
        values_under(all, j, "group_by");
        if let Some(cap) = find(j, "cap") {
            proof_with! { Ghost(root) }
            order_under(all, cap, "order");
        }
        if let Some(dedup) = find(j, "dedup") {
            proof_with! { Ghost(root) }
            values_under(all, dedup, "by");
        }
        if let Some(consumes) = find(j, "consumes") {
            proof_with! { Ghost(root) }
            values_under(all, consumes, "per");
        }
        if let Some(suppression) = find(j, "suppression") {
            proof_with! { Ghost(root) }
            values_under(all, suppression, "by");
        }
        proof_with! { Ghost(root) }
        seconds_under(all, j, "payload");
    }
}

/// The JSON value of each term of the alert level that a value writes.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        all_held(*j, r@),
)]
pub(crate) fn terms_of_alert_json(j: &Json) -> Vec<&Json> {
    let mut all = Held { all: Vec::new() };
    proof_with! { Ghost(*j) }
    alert_terms(&mut all, j);
    all.all
}

/// The value of the part at the end of a way from a part's value, or of the
/// last part on the way that the numbers lead to.
#[verus_spec(r =>
    with Ghost(root): Ghost<Json>
    requires
        sound(*start),
        holds(root, *start),
    ensures
        sound(*r),
        holds(root, *r),
)]
pub(crate) fn follow<'a>(start: &'a Json, way: &Vec<usize>) -> &'a Json {
    let mut at = start;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= way@.len(),
            sound(*at),
            holds(root, *at),
        decreases way@.len() - k,
    ))]
    while k < way.len() {
        let own = own_json(at);
        let next = way[k];
        if next >= own.len() {
            return at;
        }
        at = own[next];
        k += 1;
    }
    at
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::fs;
    use std::path::Path;

    use super::{own_json, terms_of_alert_json};
    use crate::form::{plan, predicate, step, term};
    use crate::shape::find;
    use crate::{Json, Kind, Part, all_parts, parts, parts_of_alert, read};

    /// The name of the variant of a value that is shown.
    fn variant(shown: &str) -> &str {
        shown.split([' ', '(', '{']).next().unwrap_or(shown)
    }

    /// A part as it is shown, and as its value is read by the reader of its
    /// kind.
    fn shown(part: Part<'_>, j: &Json) -> (&'static str, String, String) {
        match part {
            Part::Plan(p) => (
                "plan",
                format!("{p:?}"),
                format!("{:?}", plan(j, 64).unwrap()),
            ),
            Part::Step(s) => (
                "step",
                format!("{s:?}"),
                format!("{:?}", step(j, 64).unwrap()),
            ),
            Part::Predicate(p) => (
                "predicate",
                format!("{p:?}"),
                format!("{:?}", predicate(j, 64).unwrap()),
            ),
            Part::Term(x) => (
                "term",
                format!("{x:?}"),
                format!("{:?}", term(j, 64).unwrap()),
            ),
        }
    }

    /// Follows the way to every part under one, and compares; `met` gets the
    /// kind of each that has parts.
    fn compare(root: Part<'_>, j: &Json, name: &str, met: &mut BTreeSet<String>) {
        for found in all_parts(root) {
            let mut at = j;
            for &i in &found.way {
                at = own_json(at)[i];
            }
            let (kind, part, value) = shown(found.part, at);
            assert_eq!(part, value, "{name}: {:?}", found.way);
            let many = parts(found.part).len();
            assert_eq!(own_json(at).len(), many, "{name}: {part}");
            if many > 0 {
                met.insert(format!("{kind} {}", variant(&part)));
            }
        }
    }

    /// Compares every part of a module.
    fn module(name: &str, text: &str, met: &mut BTreeSet<String>) {
        let checked = read(text).unwrap_or_else(|all| {
            let near: String = text.chars().skip(all[0].at).take(60).collect();
            panic!("{name}: {all:?} {near}")
        });
        let (it, j) = (checked.module(), checked.json());
        let Kind::Object(plans) = &find(j, "plans").unwrap().kind else {
            panic!("{name}: no plans");
        };
        for ((_, of), (_, value)) in it.plans.iter().zip(plans) {
            compare(Part::Plan(of), value, name, met);
        }
        if let Some(alert) = &it.alert {
            let values = terms_of_alert_json(find(j, "alert").unwrap());
            let terms = parts_of_alert(alert);
            assert_eq!(values.len(), terms.len(), "{name}: the alert level");
            for (of, value) in terms.iter().zip(values) {
                compare(of.part, value, name, met);
            }
        }
    }

    /// What the fixtures of the specification lack, and each key that holds a
    /// part in more than one place.
    const MORE: &str = r#"{"mir": "1.0", "language": "l", "profile": "p",
        "plans": {
          "main": {"node": "source", "name": "events",
            "window": {"from": {"run": "start"}, "to": {"run": "end"}}},
          "old": {"node": "filter",
            "input": {"node": "alerts", "rule": "r",
              "window": {"from": {"run": "start"}, "to": {"run": "now"}}},
            "where": {"all": [
              {"some": {"field": "l"}, "as": "x", "where": {"truth": {"element": "x"}}},
              {"every": {"field": "l"}, "as": "x", "where": {"truth": {"element": "x"}}}
            ]}},
          "lists": {"node": "map", "input": {"node": "source", "name": "events"}, "set": [
            ["m", {"call": "list_map", "args": [{"field": "l"}], "as": "x", "do": {"element": "x"}}],
            ["f", {"call": "list_filter", "args": [{"field": "l"}], "as": "x",
              "where": {"truth": {"element": "x"}}}],
            ["b", {"call": "bin", "args": [{"field": "n"}], "width": 5, "origin": {"const": 1}}],
            ["c", {"box": "f", "why": "closed", "args": [{"row": true}, {"field": "a"},
              ["k", {"field": "b"}]], "holds": {"truth": {"param": "answer"}}}]
          ]},
          "sums": {"node": "window", "input": {"node": "source", "name": "events"},
            "partition": [{"field": "u"}], "missing_key": "drop",
            "order": {"open": [
              [{"by": {"field": "a"}, "dir": "asc", "missing": "first"}],
              [{"by": {"field": "b"}, "dir": "desc", "missing": "last"}]
            ], "id": "o", "reason": "r"},
            "frame": {"span": [-10, 0], "of": {"field": "n"}, "edges": "[)"},
            "reset": {"before": {"truth": {"field": "a"}}, "after": {"truth": {"field": "b"}}},
            "aggs": [{"name": "s", "agg": "list", "of": {"field": "n"},
              "where": {"truth": {"field": "a"}},
              "order": [{"by": {"field": "b"}, "dir": "asc", "missing": "last"}]}]},
          "hops": {"node": "hop", "input": {"node": "source", "name": "events"},
            "time": {"field": "$time"}, "size": "10m", "step": "5m", "as": ["a", "b"],
            "origin": {"const": 0}},
          "sessions": {"node": "session", "input": {"node": "source", "name": "events"},
            "partition": [], "order": [{"by": {"field": "a"}, "dir": "asc", "missing": "first"}],
            "time": {"field": "$time"}, "starts": {"truth": {"field": "a"}},
            "ends": {"truth": {"field": "b"}}, "as": "s"},
          "boxes": {"node": "box", "box": "b", "why": "closed",
            "inputs": [{"node": "source", "name": "events"}], "args": [{"field": "a"}]}
        },
        "alert": {"schedule": {"every": "10m", "lookback": "30m"}, "unit": "group",
          "group_by": [{"field": "u"}],
          "cap": {"n": 1, "order": [{"by": {"field": "a"}, "dir": "asc", "missing": "first"}],
            "past": "rest"},
          "dedup": {"by": [{"field": "v"}], "for": "1h"},
          "consumes": {"per": [{"field": "w"}]},
          "suppression": {"by": [{"field": "x"}], "missing_key": "drop", "what": "alert",
            "for": "1h"},
          "payload": [["p", {"field": "y"}]]}}"#;

    #[test]
    fn each_part_is_read_from_the_value_found_for_it() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../testdata/conformance/specifications-mir/valid");
        let mut met = BTreeSet::new();
        let mut many = 0;
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let text = fs::read_to_string(&path).unwrap();
            // `serde_json` reads no number beyond the doubles, which one fixture is
            // about: there the module is what stands before what is said of it.
            let of = match serde_json::from_str::<serde_json::Value>(&text) {
                Ok(fixture) => fixture["module"].to_string(),
                Err(_) => {
                    let (_, rest) = text.split_once("\"module\": ").unwrap();
                    rest.rsplit_once(",\n  \"says\"").unwrap().0.to_owned()
                }
            };
            module(&path.display().to_string(), &of, &mut met);
            many += 1;
        }
        assert!(many >= 167, "{many} fixtures");
        module("more", MORE, &mut met);
        let all = [
            "plan Source",
            "plan Alerts",
            "plan Values",
            "plan Filter",
            "plan Map",
            "plan Expand",
            "plan Write",
            "plan Hop",
            "plan Fill",
            "plan Group",
            "plan Window",
            "plan Session",
            "plan Scan",
            "plan Keep",
            "plan Union",
            "plan Join",
            "plan Sequence",
            "plan Path",
            "plan Apply",
            "plan Opaque",
            "step Step",
            "predicate All",
            "predicate Any",
            "predicate Not",
            "predicate Settle",
            "predicate Present",
            "predicate Truth",
            "predicate Some",
            "predicate Every",
            "predicate Test",
            "predicate Open",
            "term Call",
            "term Choose",
            "term Bool",
            "term Scalar",
            "term Opaque",
            "term Open",
        ];
        let lacking: Vec<&str> = all.into_iter().filter(|k| !met.contains(*k)).collect();
        assert!(lacking.is_empty(), "{lacking:?}; met {met:?}");
    }
}
