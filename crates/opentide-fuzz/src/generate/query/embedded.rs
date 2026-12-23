//! The query inside ES|QL's `KQL("…")` and `QSTR("…")` (#4475): a KQL query as
//! Elasticsearch's own grammar reads it (`opentide_kuery::elasticsearch`), or a
//! Lucene one, written into the string as a caller writes it: escaped in `"…"`,
//! as it is in `"""…"""`.
//!
//! Elasticsearch's KQL is not Kibana's (`super::kuery`), so its queries are
//! drawn here: `and` and `or` mixed in a list, `not` before a value and between
//! its words, a joiner that is text (`a:1 and`), `not(a:1)`, a quoted field
//! name, the ideographic space, the escapes of a keyword, of a space and of a
//! character by its number, nested queries of lists and groups.
//!
//! About one KQL query in eight has something Elasticsearch refuses, and some
//! strings are not escaped or not closed: [`call`] says so, and a call drawn
//! with nothing wrong is held to parse, the query inside it included
//! (`targets::lang::clean`).

use super::fieldcat::{self, Kind};
use super::fieldquery::{Cx, Spelling};
use super::lucene;
use crate::choose;
use crate::generate::Draw;

const SPELLING: Spelling = Spelling {
    joins: &[
        (6, " and "),
        (4, " or "),
        (1, " AND "),
        (1, " Or "),
        (1, "\u{3000}and\u{3000}"),
    ],
    nots: &["not ", "NOT ", "not not "],
};

/// Whether `name`, in any case, is a function whose first argument is a query.
#[must_use]
pub fn takes_a_query(name: &str) -> bool {
    is_kql(name) || name.eq_ignore_ascii_case("qstr")
}

fn is_kql(name: &str) -> bool {
    name.eq_ignore_ascii_case("kql")
}

/// A call of `name` ([`takes_a_query`]) with a drawn query, and whether it was
/// drawn something wrong, in the query or in how the string holds it.
pub fn call(d: &mut Draw<'_, '_>, name: &str) -> (String, bool) {
    let (query, wrong) = if is_kql(name) {
        kql(d)
    } else {
        lucene::drawn_from(d.reborrow(), "elastic")
    };
    // A query on its second line is placed by its line as well as by its column.
    let query = [*d.pick_ref(&["", "", "", "\n"]), &query].concat();
    let (string, broken) = literal(d, &query);
    let space = *d.pick_ref(&["", "", "", " ", " /* q */ "]);
    let options = options(d);
    (format!("{name}({space}{string}{options})"), wrong || broken)
}

/// The options map of a call, most often none.
fn options(d: &mut Draw<'_, '_>) -> &'static str {
    choose!(*d;
        8 => "",
        1 => ", {\"default_field\": \"message\"}",
        1 => ", {\"lenient\": false}",
        1 => ", {\"lenient\": \"true\"}",
        else 1 => ", {\"boost\": 2.5, \"case_insensitive\": true}",
    )
}

/// `query` as a string literal, and whether the literal is not that query:
/// written with its quotes and backslashes bare, or never closed.
fn literal(d: &mut Draw<'_, '_>, query: &str) -> (String, bool) {
    choose!(*d;
        12 => (format!("\"{}\"", escaped(query)), false),
        6 if fits_raw(query) => (format!("\"\"\"{query}\"\"\""), false),
        1 => (format!("\"{query}\""), query.contains(['"', '\\', '\n'])),
        1 => (format!("\"{}", escaped(query)), true),
        else 1 => (format!("\"{}\"", escaped(query)), false),
    )
}

/// `query` with the escapes of a `"…"` string.
fn escaped(query: &str) -> String {
    let mut out = String::with_capacity(query.len());
    for c in query.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

/// Whether a `"""…"""` string can hold `query` as it is.
fn fits_raw(query: &str) -> bool {
    !query.contains("\"\"\"") && !query.contains(['\n', '\r'])
}

/// A KQL query as Elasticsearch reads it, and whether something in it is wrong.
fn kql(d: &mut Draw<'_, '_>) -> (String, bool) {
    let mut cx = Cx::new(d.reborrow(), 3);
    let mut wrong = cx.slips.pending();
    // What its lexer takes after a backslash: a space, an operator's character, a
    // keyword, a letter and a character by its number.
    cx.escapes = &["\\ ", "\\:", "\\and", "\\u00e9", "\\N", "\\\\"];
    let text = cx.expression(&SPELLING, &mut |cx| term(cx, &mut wrong));
    (text, wrong)
}

/// One of ECS's fields, as a name and a kind.
fn field(cx: &mut Cx<'_, '_>) -> (String, Kind) {
    cx.field(fieldcat::ecs()).map_or_else(
        || ("message".to_owned(), Kind::Text),
        |f| (f.name.clone(), f.kind),
    )
}

fn term(cx: &mut Cx<'_, '_>, wrong: &mut bool) -> String {
    let (name, kind) = field(cx);
    choose!(cx.d;
        8 => format!("{name}:{}", value(cx, kind)),
        4 => format!("{name}: {}", list(cx, kind)),
        3 => range(cx, &name, kind),
        1 => format!("\"{name}\" : {}", value(cx, kind)),
        1 => format!("{}:{}", misspelt(&name), value(cx, kind)),
        2 => nested(cx, &name),
        1 => cx.word().to_owned(),
        1 => cx.phrase(),
        else 2 => refused(cx, &name, wrong),
    )
}

/// `name` without its last letter: no field of ECS, or not the one meant.
fn misspelt(name: &str) -> &str {
    let end = name.char_indices().next_back().map_or(0, |(at, _)| at);
    match name.get(..end) {
        Some(short) if !short.is_empty() && !short.ends_with('.') => short,
        _ => name,
    }
}

/// What follows `field:` for a field of `kind`, no list.
fn value(cx: &mut Cx<'_, '_>, kind: Kind) -> String {
    choose!(cx.d;
        6 => cx.plain_value(kind),
        2 => cx.phrase(),
        1 => cx.wildcard(),
        1 => "*".to_owned(),
        // Its own `escaped` only one value in ten of a text field reaches.
        1 => escape_in_a_value(cx),
        2 => format!("not {}", cx.plain_value(kind)),
        1 => format!("{} not {}", cx.word(), cx.word()),
        // A joiner that is text: the value's last word.
        1 => format!("{} {}", cx.word(), cx.d.pick_ref(&["and", "or", "OR"])),
        // A value of another kind than the field's.
        else 1 => cx.plain_value(Kind::Text),
    )
}

fn escape_in_a_value(cx: &mut Cx<'_, '_>) -> String {
    let escape = *cx.d.pick_ref(cx.escapes);
    format!("{}{escape}{}", cx.word(), cx.word())
}

/// A list of one to three values, `and` and `or` mixed: `(a or b and not c)`; a
/// value may be a list.
fn list(cx: &mut Cx<'_, '_>, kind: Kind) -> String {
    let count = 1 + cx.d.below(3);
    let mut out = String::from("(");
    for index in 0..count {
        if index > 0 {
            out.push_str(cx.d.pick_ref(&[" or ", " and ", " OR "]));
        }
        out.push_str(&item(cx, kind));
    }
    out.push(')');
    out
}

/// A value of a list: a list, a level down, one time in eight.
fn item(cx: &mut Cx<'_, '_>, kind: Kind) -> String {
    if cx.d.chance(1, 8) && cx.depth.enter() {
        let inner = list(cx, kind);
        cx.depth.leave();
        inner
    } else {
        value(cx, kind)
    }
}

/// `field > bound`: a plain value or a quoted one.
fn range(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    let op = *cx.d.pick_ref(&[">", ">=", "<", "<="]);
    let bound = cx.plain_value(kind);
    choose!(cx.d;
        2 => format!("{name} {op} {bound}"),
        1 => format!("{name}{op}{bound}"),
        else 1 => format!("{name} {op} \"{bound}\""),
    )
}

/// A nested query, `field:{ sub:x }`: every value in it has a field.
fn nested(cx: &mut Cx<'_, '_>, name: &str) -> String {
    let (a, kind) = field(cx);
    choose!(cx.d;
        3 => format!("{name}:{{ {a}:{} }}", cx.plain_value(kind)),
        1 => format!("{name}:{{ {a}:{} }}", list(cx, kind)),
        1 => format!("{name}:{{ ({a}:{} or {a}:*) and not {a}:1 }}", cx.plain_value(kind)),
        1 => format!("{name}:{{ {a}:{{ {a}:{} }} }}", cx.plain_value(kind)),
        else 1 => format!("{name}:{{ * }}"),
    )
}

/// A term Elasticsearch refuses.
fn refused(cx: &mut Cx<'_, '_>, name: &str, wrong: &mut bool) -> String {
    *wrong = true;
    choose!(cx.d;
        1 => format!("{name}:"),
        1 => format!("{name}:({}", cx.word()),
        1 => format!("{name}:{{ {} }}", cx.word()),
        1 => format!("{name}:{{ {name}:1"),
        1 => format!("{name}:{})", cx.word()),
        1 => format!("{name}:1 }} {}", cx.word()),
        // A `\u` without its four digits, and surrogates.
        1 => format!("{name}:\"{}\\u12\"", cx.word()),
        1 => format!("{name}:\"\\uD83D\\uDE00\""),
        1 => format!("{name}:\\uD83D"),
        // The quote after an escaped backslash does not close the string.
        1 => format!("{name}:\"C:\\\\\" or {name}:\"{}\"", cx.word()),
        // A backslash that escapes nothing.
        1 => format!("{name}:{}\\x", cx.word()),
        1 => format!("{name}:\\"),
        1 => format!("{name} > and"),
        1 => format!("{name} < ({})", cx.word()),
        else 1 => format!("{name}::{}", cx.word()),
    )
}

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;

    use super::super::tests::buffers;
    use super::*;

    const SEED: u64 = 0x4123_0000_0001;

    fn drawn(bytes: &[u8], name: &str) -> (String, bool) {
        call(&mut Draw::new(&mut Unstructured::new(bytes)), name)
    }

    #[test]
    fn kql_and_qstr_take_a_query_in_any_case() {
        for (name, takes) in [
            ("kql", true),
            ("KQL", true),
            ("qstr", true),
            ("Qstr", true),
            ("match", false),
            ("kql_nosuch", false),
        ] {
            assert_eq!(takes_a_query(name), takes, "{name}");
        }
        assert!(is_kql("Kql") && !is_kql("qstr"));
    }

    #[test]
    fn a_string_escapes_what_ends_it_and_what_it_escapes() {
        assert_eq!(escaped("a:\"\\é\"\n\r\t"), r#"a:\"\\é\"\n\r\t"#);
        assert!(fits_raw(r#"a:"b" and c:"""#));
        for query in ["a\"\"\"b", "a\nb", "a\rb"] {
            assert!(!fits_raw(query), "{query:?}");
        }
    }

    #[test]
    fn a_misspelt_name_lacks_its_last_letter_and_never_ends_in_a_dot() {
        assert_eq!(misspelt("host.name"), "host.nam");
        assert_eq!(misspelt("a.b"), "a.b");
        assert_eq!(misspelt("x"), "x");
    }

    /// A KQL query drawn with nothing wrong is one Elasticsearch's grammar accepts, its
    /// strings included; and most drawn wrong are refused. So a parser that refuses
    /// what is valid, or accepts anything, fails.
    #[test]
    fn a_clean_query_parses_and_most_of_the_wrong_ones_do_not() {
        let (mut wrong, mut refused) = (0usize, 0usize);
        for bytes in buffers(4_000, SEED) {
            let (text, slip) = kql(&mut Draw::new(&mut Unstructured::new(&bytes)));
            let errors: Vec<String> =
                opentide_kuery::elasticsearch::analyze(&text, opentide_lucene::parses)
                    .diagnostics
                    .into_iter()
                    .filter(|d| d.code == opentide_core::codes::KUERY_PARSE_ERROR)
                    .map(|d| d.message)
                    .collect();
            assert!(slip || errors.is_empty(), "{text}: {errors:?}");
            wrong += usize::from(slip);
            refused += usize::from(slip && !errors.is_empty());
        }
        assert!((400..2_000).contains(&wrong), "{wrong} of 4,000 wrong");
        assert!(refused * 10 > wrong * 7, "{refused} of {wrong} refused");
    }

    /// The draws hold each form Elasticsearch 8.19 does not read as 9.x does.
    #[test]
    fn every_newer_form_is_drawn() {
        use opentide_kuery::elasticsearch::{NewerForm, newer_grammar};
        let mut seen = [0usize; 3];
        for bytes in buffers(1_000, SEED ^ 1) {
            let (text, _) = kql(&mut Draw::new(&mut Unstructured::new(&bytes)));
            for (form, _) in newer_grammar(&text) {
                seen[match form {
                    NewerForm::ValueList => 0,
                    NewerForm::NotValue => 1,
                    NewerForm::InnerNot => 2,
                }] += 1;
            }
        }
        assert!(seen.iter().all(|n| *n > 10), "{seen:?}");
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("embedded.rs"),
            0x61cb_a28e_af88_156e,
            |written| {
                for bytes in buffers(3_000, SEED) {
                    for name in ["kql", "QSTR"] {
                        written.add(&drawn(&bytes, name));
                    }
                }
            },
        );
    }
}
