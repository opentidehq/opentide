//! The canonical form (specs/mir.md, "JSON form" and "Defaults & overrides").

use vstd::prelude::*;

use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json::json_text;
use crate::value::*;

verus! {

/// The members of an object under a name; of two, the last.
pub open spec fn get(j: Json, name: Text) -> Option<Json> {
    match j {
        Json::Object(of) => member(of, name),
        _ => None,
    }
}

/// The same for the members themselves.
pub open spec fn member(of: Seq<(Text, Json)>, name: Text) -> Option<Json>
    decreases of.len(),
{
    if of.len() == 0 {
        None
    } else if of.last().0 == name {
        Some(of.last().1)
    } else {
        member(of.drop_last(), name)
    }
}

/// Whether an object has a member.
pub open spec fn has_key(j: Json, name: Text) -> bool {
    get(j, name) is Some
}

/// A string.
pub open spec fn str(s: Text) -> Json {
    Json::Str(s)
}

/// "The canonical form leaves out `at`, `via`, `written`, `reason`."
pub open spec fn says_nothing(name: Text) -> bool {
    name == "at"@ || name == "via"@ || name == "written"@ || name == "reason"@
}

/// "Keys that are names (of plans, of tokenizers, the `names` of a join) […]
/// are kept whatever they are."
pub open spec fn holds_names(name: Text) -> bool {
    name == "plans"@ || name == "tokenizers"@ || name == "names"@
}

/// "And what a constant holds (`const`, `example`, the `empty` of an
/// aggregate)."
pub open spec fn holds_a_constant(of: Json, name: Text) -> bool {
    ||| name == "const"@
    ||| name == "example"@ && has_key(of, "open"@)
    ||| name == "empty"@ && has_key(of, "agg"@)
}

/// Whether a node is of this kind.
pub open spec fn is_node(j: Json, kind: Text) -> bool {
    get(j, "node"@) == Some(str(kind))
}

/// Whether a term calls this function.
pub open spec fn is_call(j: Json, name: Text) -> bool {
    get(j, "call"@) == Some(str(name))
}

/// Whether a test needs its `case`: "`exact` where `case` is not required".
pub open spec fn needs_case(j: Json) -> bool {
    match get(j, "op"@) {
        Some(Json::Str(op)) => op == "prefix"@ || op == "suffix"@ || op == "contains"@ || op
            == "glob"@ || op == "regex"@ || op == "word"@,
        _ => false,
    }
}

/// "A key left out of a module has the value this table gives."
pub open spec fn default_of(j: Json, name: Text) -> Option<Json> {
    if (is_node(j, "source"@) || is_node(j, "alerts"@)) && name == "clock"@ {
        Some(str("time"@))
    } else if (is_node(j, "source"@) || is_node(j, "alerts"@)) && name == "window"@ {
        Some(str("run"@))
    } else if has_key(j, "node"@) && name == "list_key"@ {
        Some(str("whole"@))
    } else if is_node(j, "expand"@) && name == "maps"@ {
        Some(str("one"@))
    } else if is_node(j, "hop"@) && name == "partial"@ {
        Some(str("keep"@))
    } else if is_node(j, "keep"@) && name == "ties"@ {
        Some(str("pick"@))
    } else if is_node(j, "keep"@) && name == "past"@ {
        Some(str("cut"@))
    } else if is_node(j, "keep"@) && name == "per"@ {
        Some(Json::List(Seq::empty()))
    } else if is_node(j, "join"@) && name == "clash"@ {
        Some(str("left"@))
    } else if is_node(j, "sequence"@) && name == "in_order"@ {
        Some(Json::Bool(true))
    } else if is_node(j, "sequence"@) && name == "reuse"@ {
        Some(Json::Bool(false))
    } else if is_call(j, "concat"@) && name == "missing"@ {
        Some(str("spread"@))
    } else if is_call(j, "capture"@) && name == "no_match"@ {
        Some(str("missing"@))
    } else if is_call(j, "cast"@) && name == "on_fail"@ {
        Some(str("missing"@))
    } else if is_call(j, "cast"@) && name == "fraction"@ {
        Some(str("cut"@))
    } else if has_key(j, "test"@) {
        test_default(j, name)
    } else {
        later_default(j, name)
    }
}

/// Those of what is neither a node, a call nor a test.
pub open spec fn later_default(j: Json, name: Text) -> Option<Json> {
    if has_key(j, "present"@) && name == "empty_list"@ {
        Some(Json::Bool(false))
    } else if has_key(j, "agg"@) {
        if name == "skip_missing"@ {
            Some(Json::Bool(true))
        } else if name == "one"@ {
            Some(str("missing"@))
        } else if name == "empty"@ {
            Some(
                str(
                    if get(j, "agg"@) == Some(str("list"@)) || get(j, "agg"@) == Some(str("set"@)) {
                        "list"@
                    } else {
                        "missing"@
                    },
                ),
            )
        } else {
            None
        }
    } else if has_key(j, "box"@) {
        if name == "reads"@ {
            Some(str("outside"@))
        } else if name == "same_answer"@ {
            Some(str("never"@))
        } else if name == "rows"@ {
            Some(str("any"@))
        } else {
            None
        }
    } else if has_key(j, "by"@) && has_key(j, "input"@) && has_key(j, "name"@) && !has_key(
        j,
        "within"@,
    ) && name == "times"@ {
        Some(Json::Int(1))
    } else if has_key(j, "schedule"@) && name == "trigger"@ {
        Some(Json::Object(seq![("count"@, Json::Int(0)), ("op"@, str("gt"@))]))
    } else if has_key(j, "stream"@) && name == "edges"@ {
        Some(str("[]"@))
    } else if has_key(j, "lookback"@) && name == "edges"@ {
        Some(str("[)"@))
    } else {
        None
    }
}

/// Those of a test.
pub open spec fn test_default(j: Json, name: Text) -> Option<Json> {
    if name == "match"@ || name == "elements"@ {
        Some(str("any"@))
    } else if name == "negated"@ {
        Some(Json::Bool(false))
    } else if name == "case"@ && !needs_case(j) {
        Some(str("exact"@))
    } else if name == "flags"@ {
        Some(str(Seq::empty()))
    } else if name == "wildcards"@ {
        Some(str("*?"@))
    } else {
        None
    }
}

/// A text's UTF-16 code units: RFC 8785 sorts by them.
pub open spec fn utf16(s: Text) -> Seq<int> {
    s.map_values(
        |c: char|
            {
                let n = c as int;
                if n < 0x10000 {
                    seq![n]
                } else {
                    seq![0xd800 + (n - 0x10000) / 0x400, 0xdc00 + (n - 0x10000) % 0x400]
                }
            },
    ).flatten()
}

/// The order of two texts by their code units.
pub open spec fn by_units(a: Seq<int>, b: Seq<int>) -> Order
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        numbers(a.len() as int, b.len() as int)
    } else if a[0] == b[0] {
        by_units(a.skip(1), b.skip(1))
    } else {
        numbers(a[0], b[0])
    }
}

/// Members in the order of their names, those with one name as they stood.
pub open spec fn by_name(of: Seq<(Text, Json)>) -> Seq<(Text, Json)>
    decreases of.len(),
{
    if of.len() == 0 {
        of
    } else {
        placed(by_name(of.drop_last()), of.last())
    }
}

/// Members in that order, with one more in its place.
pub open spec fn placed(of: Seq<(Text, Json)>, one: (Text, Json)) -> Seq<(Text, Json)>
    decreases of.len(),
{
    if of.len() > 0 && by_units(utf16(of.last().0), utf16(one.0)) is After {
        placed(of.drop_last(), one).push(of.last())
    } else {
        of.push(one)
    }
}

/// The members of every object in the order of their names, and no other
/// change: what a constant holds "is kept whatever it is".
pub open spec fn ordered_json(j: Json) -> Json
    decreases j, 1nat,
{
    match j {
        Json::List(_) => Json::List(ordered_items(j)),
        Json::Object(_) => Json::Object(by_name(ordered_members(j))),
        _ => j,
    }
}

/// The items of a list, each so ordered.
pub open spec fn ordered_items(j: Json) -> Seq<Json>
    decreases j, 0nat,
{
    match j {
        Json::List(of) => Seq::new(
            of.len(),
            |i: int|
                if 0 <= i < of.len() {
                    ordered_json(of[i])
                } else {
                    Json::Null
                },
        ),
        _ => Seq::empty(),
    }
}

/// The members of an object as they stand, the value of each so ordered.
pub open spec fn ordered_members(j: Json) -> Seq<(Text, Json)>
    decreases j, 0nat,
{
    match j {
        Json::Object(of) => Seq::new(
            of.len(),
            |i: int|
                if 0 <= i < of.len() {
                    (of[i].0, ordered_json(of[i].1))
                } else {
                    (Seq::empty(), Json::Null)
                },
        ),
        _ => Seq::empty(),
    }
}

/// The members of an object as they stand, the value of each in the canonical
/// form: those of an object whose keys are names.
pub open spec fn named_members(j: Json) -> Seq<(Text, Json)>
    decreases j, 0nat,
{
    match j {
        Json::Object(of) => Seq::new(
            of.len(),
            |i: int|
                if 0 <= i < of.len() {
                    (of[i].0, canonical(of[i].1))
                } else {
                    (Seq::empty(), Json::Null)
                },
        ),
        _ => Seq::empty(),
    }
}

/// A member's value in the canonical form.
pub open spec fn canonical_member(j: Json, i: int) -> Json
    decreases j, 0nat,
{
    match j {
        Json::Object(of) => if 0 <= i < of.len() {
            let (name, v) = of[i];
            if holds_a_constant(j, name) {
                ordered_json(v)
            } else if holds_names(name) && v is Object {
                Json::Object(by_name(named_members(v)))
            } else {
                canonical(v)
            }
        } else {
            Json::Null
        },
        _ => Json::Null,
    }
}

/// The items of a list, each in the canonical form.
pub open spec fn canonical_items(j: Json) -> Seq<Json>
    decreases j, 0nat,
{
    match j {
        Json::List(of) => Seq::new(
            of.len(),
            |i: int|
                if 0 <= i < of.len() {
                    canonical(of[i])
                } else {
                    Json::Null
                },
        ),
        _ => Seq::empty(),
    }
}

/// The members of an object as they stand, the value of each in the canonical
/// form.
pub open spec fn canonical_members(j: Json) -> Seq<(Text, Json)>
    decreases j, 1nat,
{
    match j {
        Json::Object(of) => Seq::new(of.len(), |i: int| (of[i].0, canonical_member(j, i))),
        _ => Seq::empty(),
    }
}

/// Whether the canonical form of an object has this member.
pub open spec fn is_said(j: Json, one: (Text, Json)) -> bool {
    !says_nothing(one.0) && default_of(j, one.0) != Some(one.1)
}

/// Those members of an object that its canonical form has.
pub open spec fn said(j: Json, of: Seq<(Text, Json)>) -> Seq<(Text, Json)>
    decreases of.len(),
{
    if of.len() == 0 {
        of
    } else if is_said(j, of.last()) {
        said(j, of.drop_last()).push(of.last())
    } else {
        said(j, of.drop_last())
    }
}

/// "The **canonical form** leaves out `at`, `via`, `written`, `reason`, and
/// every key that holds the default this spec names."
pub open spec fn canonical(j: Json) -> Json
    decreases j, 2nat,
{
    match j {
        Json::List(_) => Json::List(canonical_items(j)),
        Json::Object(_) => Json::Object(by_name(said(j, canonical_members(j)))),
        _ => j,
    }
}

/// "It is serialised by RFC 8785, except that a number keeps its type and its
/// value."
pub open spec fn canonical_text(j: Json) -> Text {
    json_text(canonical(j))
}

} // verus!
