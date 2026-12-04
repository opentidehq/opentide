//! A Sentinel or Defender query with its exclusions: the `let` statements of
//! every exclusion that applies to the tenant before the query, their filters
//! after it.

use indexmap::IndexMap;
use opentide_schema::chars::chars_of;
use vstd::prelude::*;

use crate::json::Json;

verus! {

/// What KQL reads for the escape `\c`: the character the writer escapes
/// with it, `None` for any other letter.
pub open spec fn kql_unescape(c: char) -> Option<char> {
    if c == '\\' {
        Some('\\')
    } else if c == '"' {
        Some('"')
    } else if c == 'n' {
        Some('\n')
    } else if c == 'r' {
        Some('\r')
    } else if c == 't' {
        Some('\t')
    } else {
        None
    }
}

/// How a string literal's body is read, as KQL reads it, from the text after
/// the opening quote: the value up to the first quote that is not escaped,
/// and how many characters that took, the closing quote included. `None`
/// when no quote ends it or an escape is not one of the five.
pub open spec fn kql_read(text: Seq<char>) -> Option<(Seq<char>, nat)>
    decreases text.len(),
{
    if text.len() == 0 {
        None
    } else if text[0] == '"' {
        Some((Seq::empty(), 1))
    } else if text[0] == '\\' {
        if text.len() < 2 {
            None
        } else {
            match (kql_unescape(text[1]), kql_read(text.skip(2))) {
                (Some(c), Some((rest, used))) => Some((seq![c] + rest, used + 2)),
                _ => None,
            }
        }
    } else {
        match kql_read(text.skip(1)) {
            Some((rest, used)) => Some((seq![text[0]] + rest, used + 1)),
            None => None,
        }
    }
}

/// The characters the writer puts for `c`: `\\`, `\"`, `\n`, `\r`, `\t`, or
/// `c` itself.
pub open spec fn kql_escape(c: char) -> Seq<char> {
    if c == '\\' {
        seq!['\\', '\\']
    } else if c == '"' {
        seq!['\\', '"']
    } else if c == '\n' {
        seq!['\\', 'n']
    } else if c == '\r' {
        seq!['\\', 'r']
    } else if c == '\t' {
        seq!['\\', 't']
    } else {
        seq![c]
    }
}

/// The body of the literal of `value`: each character escaped.
pub open spec fn kql_body(value: Seq<char>) -> Seq<char>
    decreases value.len(),
{
    if value.len() == 0 {
        Seq::empty()
    } else {
        kql_escape(value[0]) + kql_body(value.skip(1))
    }
}

/// One character more: its escape follows the body so far.
proof fn lemma_kql_body_push(value: Seq<char>, c: char)
    ensures
        kql_body(value.push(c)) == kql_body(value) + kql_escape(c),
    decreases value.len(),
{
    reveal_with_fuel(kql_body, 2);
    if value.len() == 0 {
        assert(value.push(c).skip(1) =~= Seq::<char>::empty());
        assert(value.push(c)[0] == c);
        assert(kql_body(Seq::<char>::empty()) == Seq::<char>::empty());
        assert(kql_escape(c) + Seq::<char>::empty() =~= kql_escape(c));
    } else {
        assert(value.push(c).skip(1) =~= value.skip(1).push(c));
        lemma_kql_body_push(value.skip(1), c);
        assert(value.push(c)[0] == value[0]);
        assert(kql_escape(value[0]) + (kql_body(value.skip(1)) + kql_escape(c)) =~= (kql_escape(
            value[0],
        ) + kql_body(value.skip(1))) + kql_escape(c));
    }
}

/// The body is read back as the value, and ends where the closing quote
/// is, whatever follows it: no quote of the body ends it early.
proof fn lemma_kql_read_body(value: Seq<char>, rest: Seq<char>)
    ensures
        kql_read(kql_body(value) + seq!['"'] + rest) == Some((value, kql_body(value).len() + 1)),
    decreases value.len(),
{
    reveal_with_fuel(kql_read, 2);
    reveal_with_fuel(kql_body, 2);
    let text = kql_body(value) + seq!['"'] + rest;
    if value.len() == 0 {
        assert(kql_body(value) =~= Seq::<char>::empty());
        assert(text =~= seq!['"'] + rest);
        assert(text[0] == '"');
    } else {
        let c = value[0];
        let tail = value.skip(1);
        lemma_kql_read_body(tail, rest);
        let after = kql_body(tail) + seq!['"'] + rest;
        let e = kql_escape(c);
        assert(text =~= e + after);
        if c == '\\' || c == '"' || c == '\n' || c == '\r' || c == '\t' {
            assert(e.len() == 2);
            assert(text[0] == '\\');
            assert(text[1] == e[1]);
            assert(text.skip(2) =~= after);
            assert(kql_unescape(e[1]) == Some(c));
            assert(kql_body(value) =~= e + kql_body(tail));
            assert(seq![c] + tail =~= value);
        } else {
            assert(e =~= seq![c]);
            assert(text[0] == c);
            assert(text.skip(1) =~= after);
            assert(kql_body(value) =~= seq![c] + kql_body(tail));
            assert(seq![c] + tail =~= value);
        }
    }
}

/// The body of `value` holds no line break, whatever the value.
proof fn lemma_kql_body_one_line(value: Seq<char>)
    ensures
        forall|i: int|
            0 <= i < kql_body(value).len() ==> kql_body(value)[i] != '\n' && kql_body(value)[i]
                != '\r',
    decreases value.len(),
{
    reveal_with_fuel(kql_body, 2);
    if value.len() > 0 {
        lemma_kql_body_one_line(value.skip(1));
        let e = kql_escape(value[0]);
        let t = kql_body(value.skip(1));
        assert forall|i: int| 0 <= i < kql_body(value).len() implies kql_body(value)[i] != '\n'
            && kql_body(value)[i] != '\r' by {
            assert(kql_body(value) =~= e + t);
            if i >= e.len() {
                assert((e + t)[i] == t[i - e.len()]);
            } else {
                assert((e + t)[i] == e[i]);
            }
        }
    }
}

/// `value` as a double-quoted KQL string literal (`kql_string`): `"`, the
/// body (`\\`, `\"`, `\n`, `\r` and `\t` for the characters that need them),
/// `"`. Read as KQL reads a literal it gives `value` back and ends at its last
/// character; it holds no line break.
pub fn kql_string(value: &str) -> (r: String)
    ensures
        r@ == seq!['"'] + kql_body(value@) + seq!['"'],
        kql_read(r@.skip(1)) == Some((value@, (r@.len() - 1) as nat)),
        forall|i: int| 0 <= i < r@.len() ==> r@[i] != '\n' && r@[i] != '\r',
{
    let chars = chars_of(value);
    let mut out = String::new();
    out.push('"');
    let mut i = 0;
    while i < chars.len()
        invariant
            0 <= i <= chars@.len(),
            chars@ == value@,
            out@ == seq!['"'] + kql_body(chars@.take(i as int)),
        decreases chars.len() - i,
    {
        let c = chars[i];
        proof {
            let before = chars@.take(i as int);
            assert(chars@.take(i as int + 1) =~= before.push(c));
            lemma_kql_body_push(before, c);
            assert(seq!['"'] + (kql_body(before) + kql_escape(c)) =~= (seq!['"'] + kql_body(before))
                + kql_escape(c));
        }
        if c == '\\' {
            out.push('\\');
            out.push('\\');
        } else if c == '"' {
            out.push('\\');
            out.push('"');
        } else if c == '\n' {
            out.push('\\');
            out.push('n');
        } else if c == '\r' {
            out.push('\\');
            out.push('r');
        } else if c == '\t' {
            out.push('\\');
            out.push('t');
        } else {
            out.push(c);
        }
        i += 1;
    }
    out.push('"');
    proof {
        assert(chars@.take(chars@.len() as int) =~= chars@);
        let body = kql_body(value@);
        assert(out@ =~= seq!['"'] + body + seq!['"']);
        lemma_kql_read_body(value@, Seq::empty());
        assert((body + seq!['"'] + Seq::<char>::empty()) =~= out@.skip(1));
        lemma_kql_body_one_line(value@);
        assert forall|j: int| 0 <= j < out@.len() implies out@[j] != '\n' && out@[j] != '\r' by {
            if j > 0 && j < out@.len() - 1 {
                assert(out@[j] == body[j - 1]);
            }
        }
    }
    out
}

} // verus!

/// A float as a KQL `real` literal: the shortest digits that read back, with
/// a decimal point or an exponent so that KQL reads a real and not a long
/// (`1.0`, `1.5e-7`), and `real(nan)`, `real(+inf)`, `real(-inf)` for the
/// values no digits write.
fn kql_real(float: f64) -> String {
    if float.is_nan() {
        "real(nan)".to_owned()
    } else if float.is_infinite() {
        if float > 0.0 {
            "real(+inf)"
        } else {
            "real(-inf)"
        }
        .to_owned()
    } else {
        format!("{float:?}")
    }
}

/// A `let` value as KQL writes it, or `None` for a type KQL has no literal for
/// (`null`, a list or a mapping): [`compile_query`] then leaves that
/// variable out, without a warning.
fn let_literal(value: &Json) -> Option<String> {
    match value {
        Json::Bool(flag) => Some(if *flag { "true" } else { "false" }.to_owned()),
        Json::Int(integer) => Some(integer.to_string()),
        Json::UInt(integer) => Some(integer.to_string()),
        Json::Float(float) => Some(kql_real(*float)),
        Json::Str(text) => Some(kql_string(text)),
        Json::Null | Json::Array(_) | Json::Object(_) => None,
    }
}

/// The query `base` with the exclusions (`[{query, tenant, let}]`, as the
/// block holds them) that name `tenant` or no tenant.
pub fn compile_query(base: &str, exclusions: Option<&Json>, tenant: &str) -> String {
    let mut lets: IndexMap<String, String> = IndexMap::new();
    let mut filters: Vec<String> = Vec::new();
    if let Some(Json::Array(exclusions)) = exclusions {
        for exclusion in exclusions {
            let applies = match exclusion.get("tenant") {
                Some(Json::Str(name)) => name == tenant || name.is_empty(),
                Some(value) => value.is_null(),
                None => true,
            };
            if !applies {
                continue;
            }
            if let Some(query) = exclusion.get("query").and_then(Json::as_str) {
                filters.push(query.to_owned());
            }
            if let Some(Json::Object(variables)) = exclusion.get("let") {
                for (name, value) in variables {
                    if let Some(literal) = let_literal(value) {
                        // The last definition wins, in the place of the first.
                        lets.insert(name.clone(), literal);
                    }
                }
            }
        }
    }
    let mut query = base.to_owned();
    if !lets.is_empty() {
        let statements: Vec<String> = lets
            .iter()
            .map(|(name, value)| format!("let {name} = {value};"))
            .collect();
        query = format!("{}\n{query}", statements.join("\n"));
    }
    if !filters.is_empty() {
        query = format!("{query}\n{}", filters.join("\n"));
    }
    query
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exclusions(yaml: &str) -> Json {
        let document = opentide_schema::node::load(yaml).unwrap();
        Json::from_node(document.root_node().unwrap())
    }

    #[test]
    fn exclusions_for_the_tenant_or_none_apply() {
        let list = exclusions(
            "- {query: '| where A', tenant: one, let: {x: 1, y: \"a\\\\b\"}}\n\
             - {query: '| where B', tenant: two}\n\
             - {query: '| where C', let: {x: true, z: 1.5, w: [1]}}\n",
        );
        assert_eq!(
            compile_query("T", Some(&list), "one"),
            "let x = true;\nlet y = \"a\\\\b\";\nlet z = 1.5;\nT\n| where A\n| where C"
        );
        assert_eq!(
            compile_query("T", Some(&list), "two"),
            "let x = true;\nlet z = 1.5;\nT\n| where B\n| where C"
        );
        assert_eq!(compile_query("T", None, "two"), "T");
    }

    /// An exclusion with no tenant, or a `null` one, applies to every
    /// tenant; a tenant that is not text (`false`, `0`) names none.
    #[test]
    fn an_exclusion_whose_tenant_is_not_text_applies_to_no_tenant() {
        let list = exclusions(
            "- {query: '| where A', tenant: null}\n\
             - {query: '| where B', tenant: false}\n\
             - {query: '| where C', tenant: 0}\n",
        );
        assert_eq!(compile_query("T", Some(&list), "one"), "T\n| where A");
    }

    #[test]
    fn float_lets_are_kql_reals() {
        // The shortest digits that read back, with a point or an exponent.
        let list =
            exclusions("- {let: {big: 1.0e+16, small: 1.0e-5, whole: 1.0e+15, half: 0.5}}\n");
        assert_eq!(
            compile_query("T", Some(&list), "one"),
            "let big = 1e16;\nlet small = 1e-5;\nlet whole = 1000000000000000.0;\n\
             let half = 0.5;\nT"
        );
    }

    #[test]
    fn strings_are_escaped() {
        assert_eq!(
            kql_string("C:\\Temp\\\t\"x\""),
            "\"C:\\\\Temp\\\\\\t\\\"x\\\"\""
        );
    }
}
