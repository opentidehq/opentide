//! Regular expressions that the specification does not read (`specs/mir.md`,
//! "Regular expressions"): the part that holds one becomes a box, and the rest
//! of the module stays as it is.
//!
//! It is done once, over the finished draft ([`crate::session::Session::finish_boxing`]),
//! so that no language can forget it.
//!
//! What is proved: only what [`instead`] gives something for is changed, never
//! what a constant holds, and where no pattern is reported nothing at all is.

#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Kind as Is, is_pattern_read};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use opentide_semantics::text::Asks;
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

use crate::form::{Json, boolean, copy, list, object, text, under};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_json, listed, members_of};

verus! {

/// Whether a part holds a pattern that is not read, and what is there instead.
pub uninterp spec fn box_of(j: formal::Json) -> Option<formal::Json>;

/// Whether what is under this key is a value, which is no part of the module
/// whatever it looks like: a constant, an example, or what an aggregate gives
/// for no rows.
pub open spec fn is_held(key: Seq<char>) -> bool {
    key == "const"@ || key == "example"@ || key == "empty"@
}

/// A value with the parts in it that hold such a pattern as boxes, from the
/// inside out.
pub open spec fn boxed(j: formal::Json) -> formal::Json
    decreases j, 1nat,
{
    match box_of(boxed_inside(j)) {
        Some(instead) => instead,
        None => boxed_inside(j),
    }
}

/// The same of what is in it alone.
pub open spec fn boxed_inside(j: formal::Json) -> formal::Json
    decreases j, 0nat,
{
    match j {
        formal::Json::List(of) => formal::Json::List(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        boxed(of[i])
                    } else {
                        formal::Json::Null
                    },
            ),
        ),
        formal::Json::Object(of) => formal::Json::Object(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        (
                            of[i].0,
                            if is_held(of[i].0) {
                                of[i].1
                            } else {
                                boxed(of[i].1)
                            },
                        )
                    } else {
                        (Seq::empty(), formal::Json::Null)
                    },
            ),
        ),
        _ => j,
    }
}

/// The same of named values.
pub open spec fn boxed_all(of: Seq<(Seq<char>, formal::Json)>) -> Seq<(Seq<char>, formal::Json)> {
    Seq::new(of.len(), |i: int| (of[i].0, boxed(of[i].1)))
}

} // verus!

#[verus_spec(r => ensures r == is_held(key@))]
fn is_value(key: &str) -> bool {
    key == "const" || key == "example" || key == "empty"
}

/// A value with the parts in it that hold a pattern that is not read as boxes.
/// Adds the first such pattern of each to those found.
#[verus_spec(r =>
    ensures
        json(r) == boxed(json(of)),
        old(found)@.len() <= final(found)@.len(),
        final(found)@.len() == old(found)@.len() ==> json(r) == json(of),
    decreases json(of),
)]
pub(crate) fn boxing(of: Json, found: &mut Vec<String>) -> Json {
    proof! { lemma_json(of); }
    proof_decl! { let ghost j = json(of); }
    let at = of.at;
    let kind = match of.kind {
        Is::List(items) => {
            let mut all: Vec<Json> = Vec::with_capacity(items.len());
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == items@,
                    j == json(of),
                    j == listed(items@),
                    all@.len() == iter.index(),
                    old(found)@.len() <= found@.len(),
                    forall|k: int| 0 <= k < all@.len() ==> json(#[trigger] all@[k]) == boxed(j->List_0[k]),
                    found@.len() == old(found)@.len() ==>
                        forall|k: int| 0 <= k < all@.len() ==> json(#[trigger] all@[k]) == j->List_0[k],
            ))]
            for item in items {
                proof! { assert(j->List_0[iter.index() as int] == json(item)); }
                all.push(boxing(item, found));
            }
            Is::List(all)
        }
        Is::Object(members) => {
            let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == members@,
                    j == json(of),
                    j == formal::Json::Object(members_of(members@)),
                    all@.len() == iter.index(),
                    old(found)@.len() <= found@.len(),
                    forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k]).0@ == j->Object_0[k].0
                        && json(all@[k].1) == if is_held(j->Object_0[k].0) { j->Object_0[k].1 } else { boxed(j->Object_0[k].1) },
                    found@.len() == old(found)@.len() ==>
                        forall|k: int| 0 <= k < all@.len() ==> json((#[trigger] all@[k]).1) == j->Object_0[k].1,
            ))]
            for (name, member) in members {
                proof! {
                    assert(j->Object_0[iter.index() as int].0 == name@);
                    assert(j->Object_0[iter.index() as int].1 == json(member));
                }
                let member = if is_value(&name) {
                    member
                } else {
                    boxing(member, found)
                };
                all.push((name, member));
            }
            Is::Object(all)
        }
        kind => kind,
    };
    let inside = Json { at, kind };
    proof! {
        lemma_json(inside);
        assert(j is List ==> json(inside)->List_0 =~= boxed_inside(j)->List_0);
        assert(j is Object ==> json(inside)->Object_0 =~= boxed_inside(j)->Object_0);
        assert(json(inside) == boxed_inside(j));
        assert(found@.len() == old(found)@.len() && j is List ==> json(inside)->List_0 =~= j->List_0);
        assert(found@.len() == old(found)@.len() && j is Object ==> json(inside)->Object_0 =~= j->Object_0);
    }
    match instead(&inside) {
        Some((pattern, instead)) => {
            found.push(pattern);
            instead
        }
        None => inside,
    }
}

/// What stands for a part that holds a pattern that is not read, with that
/// pattern: a test that asks whether the box is true, or the box itself.
// unproved(pending #5358): which patterns a part holds, and that its box is one
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some((_, it)) ==> box_of(json(*of)) == Some(json(it)),
        r is None ==> box_of(json(*of)) is None,
)]
fn instead(of: &Json) -> Option<(String, Json)> {
    let Is::Object(members) = &of.kind else {
        return None;
    };
    let is = |key: &str, word: &str| under(of, key).and_then(word_of) == Some(word);
    let items = |key: &str| match under(of, key).map(|list| &list.kind) {
        Some(Is::List(items)) => items.as_slice(),
        _ => &[],
    };
    // One match, all of them, or both where the module leaves it open.
    let asked = |key: &str, yes: Asks, no: Asks| match under(of, key).map(|is| &is.kind) {
        Some(Is::Bool(true)) => vec![yes],
        Some(Is::Bool(false)) | None => vec![no],
        Some(_) => vec![yes, no],
    };
    let mut patterns = Vec::new();
    let (name, asks, args) = if is("op", "regex") {
        let asks = match under(of, "span").and_then(word_of) {
            Some("whole") => vec![Asks::Whole],
            Some(_) => vec![Asks::Part],
            None => vec![Asks::Whole, Asks::Part],
        };
        let values = items("values");
        for value in values {
            constants(value, &mut patterns);
        }
        let args = under(of, "test").into_iter().chain(values);
        ("regex", asks, args.map(copy).collect())
    } else if is("call", "capture") {
        let pattern = under(of, "pattern").and_then(word_of)?;
        patterns.push(pattern);
        let mut args: Vec<Json> = items("args").iter().map(copy).collect();
        args.push(constant(text(pattern)));
        ("capture", asked("all", Asks::Groups, Asks::First), args)
    } else if is("call", "replace") && under(of, "dialect").is_some() {
        let args = items("args");
        constants(args.get(1)?, &mut patterns);
        let asks = asked("first", Asks::First, Asks::Groups);
        ("replace", asks, args.iter().map(copy).collect())
    } else {
        return None;
    };
    let unread = first_unread(of, &asks, &patterns)?.to_owned();
    Some((unread, box_for(name, args, of.at, members)))
}

/// The box of a part with these members, or the test that asks whether it is
/// true. An environment answers a box by its name and arguments, so every
/// option is an argument with its name: two parts that differ in one, such as
/// the group they capture, have to be two questions. Nothing but the arguments
/// decides the answer, and where the host has none it is `missing`, as in the
/// boxes that the lowerings make: the rest of the query goes on.
fn box_for(name: &str, mut args: Vec<Json>, at: usize, members: &[(String, Json)]) -> Json {
    const AROUND: [&str; 6] = ["missing", "negated", "written", "from", "at", "via"];
    let is_test = name == "regex";
    let around = &AROUND[if is_test { 0 } else { 2 }..];
    let said = ["test", "op", "values", "call", "args", "pattern"];
    for (key, of) in members {
        if !around.contains(&key.as_str()) && !said.contains(&key.as_str()) {
            args.push(list(vec![text(key), option(of)]));
        }
    }
    let mut made = vec![
        ("box", text(name)),
        ("args", list(args)),
        ("why", text("unsupported")),
        ("reads", text("args")),
        ("same_answer", text("always")),
        ("on_failure", text("missing")),
    ];
    if is_test {
        made = vec![
            ("test", object(made)),
            ("op", text("eq")),
            ("values", list(vec![constant(boolean(true))])),
        ];
    }
    for (key, of) in members {
        if around.contains(&key.as_str()) {
            made.push((key, copy(of)));
        }
    }
    let mut made = object(made);
    made.at = at;
    made
}

fn constant(of: Json) -> Json {
    object(vec![("const", of)])
}

/// What an option is set to, as a term. An open one stays open, over the same
/// candidates.
fn option(of: &Json) -> Json {
    let (Is::Object(members), Some(Is::List(_))) =
        (&of.kind, under(of, "open").map(|any| &any.kind))
    else {
        return constant(copy(of));
    };
    let each = members.iter().map(|(key, of)| match &of.kind {
        Is::List(any) if key == "open" => {
            let any = any.iter().map(|one| constant(copy(one))).collect();
            (key.as_str(), list(any))
        }
        _ => (key.as_str(), copy(of)),
    });
    object(each.collect())
}

/// The texts a term is, where it is a constant or an open one of them.
fn constants<'j>(of: &'j Json, to: &mut Vec<&'j str>) {
    if let Some(text) = under(of, "const").and_then(word_of) {
        to.push(text);
    } else if let Some(Is::List(any)) = under(of, "open").map(|any| &any.kind) {
        for one in any {
            constants(one, to);
        }
    }
}

/// The first of some patterns that is not read, under each letter case the part
/// may have.
fn first_unread<'j>(of: &Json, asks: &[Asks], patterns: &[&'j str]) -> Option<&'j str> {
    let dialect = under(of, "dialect")
        .and_then(word_of)
        .and_then(dialect_of)?;
    let flags = under(of, "flags").and_then(word_of).unwrap_or_default();
    let case = under(of, "case");
    let cases: Vec<Case> = match case
        .and_then(|case| under(case, "open"))
        .map(|any| &any.kind)
    {
        Some(Is::List(any)) => any.iter().filter_map(word_of).filter_map(case_of).collect(),
        Some(_) => vec![Case::Exact, Case::Ascii, Case::Simple],
        None => vec![
            case.and_then(word_of)
                .and_then(case_of)
                .unwrap_or(Case::Exact),
        ],
    };
    patterns.iter().copied().find(|pattern| {
        cases.iter().any(|case| {
            asks.iter()
                .any(|asks| !is_pattern_read(dialect, pattern, flags, *case, *asks))
        })
    })
}

fn word_of(of: &Json) -> Option<&str> {
    match &of.kind {
        Is::Str(word) => Some(word),
        _ => None,
    }
}

fn dialect_of(word: &str) -> Option<Dialect> {
    Some(match word {
        "re2" => Dialect::Re2,
        "pcre" => Dialect::Pcre,
        "java" => Dialect::Java,
        "rust" => Dialect::Rust,
        "oniguruma" => Dialect::Oniguruma,
        "lucene" => Dialect::Lucene,
        _ => return None,
    })
}

fn case_of(word: &str) -> Option<Case> {
    Some(match word {
        "exact" => Case::Exact,
        "ascii" => Case::Ascii,
        "simple" => Case::Simple,
        "full" => Case::Full,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::{Is, Json, boxing};
    use opentide_mir::read_text;

    fn read(part: &str) -> Json {
        read_text(part).unwrap_or_else(|at| panic!("{at}: {part}"))
    }

    fn same(a: &Json, b: &Json) -> bool {
        match (&a.kind, &b.kind) {
            (Is::Null, Is::Null) => true,
            (Is::Bool(a), Is::Bool(b)) => a == b,
            (Is::Int(a), Is::Int(b)) => a == b,
            (Is::Str(a), Is::Str(b)) => a == b,
            (Is::List(a), Is::List(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
            }
            (Is::Object(a), Is::Object(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.0 == b.0 && same(&a.1, &b.1))
            }
            _ => false,
        }
    }

    /// Whether a part becomes another, and how many patterns were found in it.
    #[track_caller]
    fn becomes(part: &str, other: &str, many: usize) {
        let mut found = Vec::new();
        let of = boxing(read(part), &mut found);
        assert!(same(&of, &read(other)), "{part}");
        assert_eq!(found.len(), many, "{part}");
    }

    #[track_caller]
    fn stays(part: &str) {
        becomes(part, part, 0);
    }

    #[track_caller]
    fn is_boxed(part: &str) {
        let mut found = Vec::new();
        assert!(
            !same(&boxing(read(part), &mut found), &read(part)),
            "{part}"
        );
        assert_eq!(found.len(), 1, "{part}");
    }

    #[test]
    fn what_a_test_says_beside_its_pattern_stays() {
        let of = r#"{"test":{"field":"a"},"op":"regex","values":[{"const":"b"},{"const":"\\p{Greek}"}],"case":"exact","dialect":"re2","span":"part","missing":true,"negated":true,"written":"!~","at":[1,2]}"#;
        let to = r#"{"test":{"box":"regex","args":[{"field":"a"},{"const":"b"},{"const":"\\p{Greek}"},["case",{"const":"exact"}],["dialect",{"const":"re2"}],["span",{"const":"part"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"},"op":"eq","values":[{"const":true}],"missing":true,"negated":true,"written":"!~","at":[1,2]}"#;
        becomes(of, to, 1);
        // The same inside another part, whose own members stay.
        let around = |part: &str| format!(r#"{{"any":[{part},{part}],"at":[0,2]}}"#);
        becomes(&around(of), &around(to), 2);
    }

    #[test]
    fn a_call_keeps_its_arguments() {
        becomes(
            r#"{"call":"capture","args":[{"field":"a"}],"pattern":"\\p{Greek}","dialect":"java","case":"exact","at":[1,2]}"#,
            r#"{"box":"capture","args":[{"field":"a"},{"const":"\\p{Greek}"},["dialect",{"const":"java"}],["case",{"const":"exact"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing","at":[1,2]}"#,
            1,
        );
        becomes(
            r#"{"call":"replace","args":[{"field":"a"},{"const":"\\p{Greek}"},{"const":""}],"dialect":"java","case":"exact"}"#,
            r#"{"box":"replace","args":[{"field":"a"},{"const":"\\p{Greek}"},{"const":""},["dialect",{"const":"java"}],["case",{"const":"exact"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}"#,
            1,
        );
        // Without a dialect the text is no pattern.
        stays(
            r#"{"call":"replace","args":[{"field":"a"},{"const":"\\p{Greek}"},{"const":""}],"case":"exact"}"#,
        );
    }

    #[test]
    fn every_reading_of_an_open_part_is_asked() {
        let test = |values: &str, case: &str| {
            format!(
                r#"{{"test":{{"field":"a"}},"op":"regex","values":[{values}],"case":{case},"dialect":"re2","span":"part","missing":false}}"#
            )
        };
        let one = r#"{"const":"a"}"#;
        let other = r#"{"open":[{"const":"a"},{"const":"\\p{Greek}"}],"id":"x","reason":"y"}"#;
        stays(&test(one, r#""simple""#));
        stays(&test(
            one,
            r#"{"open":["exact","simple"],"id":"x","reason":"y"}"#,
        ));
        is_boxed(&test(other, r#""exact""#));
        // Under `full` no pattern is read.
        is_boxed(&test(
            one,
            r#"{"open":["exact","full"],"id":"x","reason":"y"}"#,
        ));
        // A pattern that an event holds is not known here.
        stays(&test(r#"{"field":"b"}"#, r#""exact""#));
    }

    #[test]
    fn what_is_asked_of_a_pattern_counts() {
        // More than the first match is not read in Oniguruma's dialect.
        let capture = |more: &str| {
            format!(
                r#"{{"call":"capture","args":[{{"field":"a"}}],"pattern":"a","dialect":"oniguruma","case":"exact"{more}}}"#
            )
        };
        stays(&capture(""));
        is_boxed(&capture(r#","all":true"#));
        let replace = |more: &str| {
            format!(
                r#"{{"call":"replace","args":[{{"field":"a"}},{{"const":"a"}},{{"const":""}}],"dialect":"oniguruma","case":"exact"{more}}}"#
            )
        };
        stays(&replace(r#","first":true"#));
        is_boxed(&replace(""));
    }

    #[test]
    fn parts_that_differ_in_an_option_are_boxes_that_differ() {
        let capture = |more: &str| {
            let part = format!(
                r#"{{"call":"capture","args":[{{"field":"a"}}],"pattern":"\\p{{Greek}}","dialect":"re2"{more}}}"#
            );
            boxing(read(&part), &mut Vec::new())
        };
        let every = [
            "",
            r#","case":"simple""#,
            r#","group":1"#,
            r#","group":2"#,
            r#","all":true"#,
            r#","all":true,"max":5"#,
            r#","no_match":"empty""#,
            r#","flags":"s""#,
            r#","lists":"each""#,
        ];
        for (n, one) in every.iter().enumerate() {
            for other in &every[..n] {
                assert!(!same(&capture(one), &capture(other)), "{one} {other}");
            }
        }
        // An open one is open in the box too.
        becomes(
            r#"{"call":"capture","args":[],"pattern":"\\p{Greek}","dialect":"re2","case":{"open":["exact","simple"],"id":"x","reason":"y"}}"#,
            r#"{"box":"capture","args":[{"const":"\\p{Greek}"},["dialect",{"const":"re2"}],["case",{"open":[{"const":"exact"},{"const":"simple"}],"id":"x","reason":"y"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}"#,
            1,
        );
    }

    #[test]
    fn a_value_is_no_part_whatever_it_looks_like() {
        let part = r#"{"call":"capture","pattern":"\\p{Greek}","dialect":"re2","case":"exact"}"#;
        for key in ["const", "example", "empty"] {
            stays(&format!(r#"{{"{key}":{part}}}"#));
        }
        is_boxed(&format!(r#"{{"of":{part}}}"#));
    }
}
