//! Whether a term that is a constant is written as a module can hold it. A row
//! of the profile may take the constant out of its term, so that has to be what
//! the term is.
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Json, Kind as Is, duration, time};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, constant, exactly, is_span, is_via, only, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept::lemma_lacks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Term, under};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::told::alike;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, comes, worth_any};

verus! {

/// Whether a value with a constant is read as that constant.
pub(super) open spec fn is_own(j: formal::Json) -> bool {
    get(j, "const"@) is Some ==> (constant(j) matches Some(v) && says_term(
        j,
        means::Term::Const(v),
    ))
}

/// The constant that a term is written as, where it is one that can be read.
pub(super) open spec fn constant_in(of: Term) -> Option<Value> {
    if get(of.formal(), "const"@) is Some {
        constant(of.formal())
    } else {
        None
    }
}

// ------------------------------------------------------------------ constants
/// The text that a term writes as a constant, without a type.
pub(in crate::kql) open spec fn constant_text(of: Term) -> Option<Text> {
    match (get(of.formal(), "const"@), get(of.formal(), "type"@)) {
        (Some(formal::Json::Str(s)), Some(formal::Json::Str(_))) => None,
        (Some(formal::Json::Str(s)), _) => Some(s),
        _ => None,
    }
}

/// The whole number that a term writes as a constant. One that 64 bits do not
/// hold is none.
pub(in crate::kql) open spec fn constant_int(of: Term) -> Option<int> {
    match (get(of.formal(), "const"@), get(of.formal(), "type"@), of.const_member()) {
        (Some(formal::Json::Int(n)), Some(formal::Json::Str(_)), _) => None,
        (Some(formal::Json::Int(n)), _, Some(v)) => if v.kind is Int {
            Some(n)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a term of a whole number that can be read is one that the code reads as one: a
/// number that 64 bits hold may be written as a longer one, which the code leaves.
pub(in crate::kql) open spec fn is_counted(of: Term) -> bool {
    constant_in(of) matches Some(Value::Int(n)) ==> constant_int(of) == Some(n)
}

/// The keys of a constant.
spec fn keys_of() -> Seq<Text> {
    seq!["const"@, "type"@, "from"@]
}

/// A value of these keys, whose constant can be read, is read as it.
proof fn lemma_own(j: formal::Json)
    requires
        only(j, keys_of()),
        get(j, "from"@) is None,
        constant(j) is Some,
    ensures
        is_own(j),
{
    let v = constant(j)->0;
    assert(get(j, "field"@) is None) by {
        letters!["field" "const" "type" "from" "at" "via" "written"];
        let keys = keys_of();
        assert(keys[0] == "const"@ && keys[1] == "type"@ && keys[2] == "from"@);
        assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] != "field"@ by {
            assert(keys[i].len() != 5 || keys[i][0] != 'f');
        }
        assert("field"@.len() == 5 && "at"@.len() == 2 && "via"@.len() == 3 && "written"@.len()
            == 7);
        lemma_lacks(j, keys, "field"@);
    }
    if get(j, "const"@) is Some {
        reveal(says_term);
        reveal(form::readers);
        reveal(form::term_form);
        assert(form::term_form(readers(0), j) == Some(means::Term::Const(v)));
        assert((readers(1).term)(j) == Some(means::Term::Const(v)));
    }
}

/// What a constant that is its own comes to is that constant.
pub(super) proof fn lemma_comes_to_its_own(w: World, of: Term, at: Scope, may: Comes)
    requires
        is_own(of.formal()),
        worth_any(w, of, at, may),
        get(of.formal(), "const"@) is Some,
    ensures
        constant(of.formal()) matches Some(v) && may(Ok::<Value, _>(v)),
{
    let v = constant(of.formal())->0;
    let x = means::Term::Const(v);
    reveal(comes);
    reveal(term);
    assert(comes(w, x, at, may));
    assert(alike(at, at));
    assert(term(w, x, at) == Ok::<Value, opentide_semantics::env::Stop>(v));
}

/// Whether a value is read as the column of the row by this name: what a test reads of it, or
/// what the row has there.
pub(in crate::kql) open spec fn is_itself(j: formal::Json, name: Text) -> bool {
    ||| says_term(j, means::Term::Field(name, None))
    ||| says_term(j, means::Term::Held(name, None))
}

/// The keys of a term that no column has.
spec fn of_others(key: Text) -> bool {
    key == "const"@ || key == "call"@ || key == "choose"@ || key == "bool"@ || key == "scalar"@
        || key == "run"@ || key == "param"@ || key == "element"@ || key == "row"@ || key == "box"@
        || key == "of"@
}

/// A value with one of the two keys alone, and its place, is read so.
#[verifier::spinoff_prover]
proof fn lemma_itself(j: formal::Json, key: Text, name: Text)
    requires
        key == "field"@ || key == "held"@,
        only(j, seq![key]),
        get(j, key) == Some(formal::Json::Str(name)),
        name.len() > 0,
    ensures
        is_itself(j, name),
{
    letters!["field" "held" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row"
        "box" "of" "at" "via" "written"];
    let keys = seq![key];
    assert(keys[0] == key);
    assert(key.len() == 5 && key[0] == 'f' || key.len() == 4 && key[0] == 'h');
    assert("const"@[0] == 'c' && "call"@[0] == 'c' && "bool"@[0] == 'b' && "param"@[0] == 'p');
    assert forall|other: Text| of_others(other) implies #[trigger] get(j, other) is None by {
        assert(!keys.contains(other));
        lemma_lacks(j, keys, other);
    }
    assert(key == "held"@ ==> get(j, "field"@) is None) by {
        if key == "held"@ {
            assert("field"@.len() == 5 && "held"@.len() == 4);
            assert(!keys.contains("field"@));
            lemma_lacks(j, keys, "field"@);
        }
    }
    assert(of_others("const"@) && of_others("call"@) && of_others("choose"@) && of_others("bool"@)
        && of_others("scalar"@) && of_others("run"@) && of_others("param"@) && of_others("element"@)
        && of_others("row"@) && of_others("box"@) && of_others("of"@));
    assert(only(j, seq!["field"@, "of"@]) || key != "field"@) by {
        lemma_more_keys(j, key);
    }
    assert(only(j, seq!["held"@, "of"@]) || key != "held"@) by {
        lemma_more_keys(j, key);
    }
    reveal(says_term);
    reveal(form::readers);
    reveal(form::term_form);
    let x = if key == "field"@ {
        means::Term::Field(name, None)
    } else {
        means::Term::Held(name, None)
    };
    assert(form::term_form(readers(0), j) == Some(x));
    assert((readers(1).term)(j) == Some(x));
}

/// One key more may be there.
proof fn lemma_more_keys(j: formal::Json, key: Text)
    requires
        only(j, seq![key]),
    ensures
        only(j, seq![key, "of"@]),
{
    reveal(only);
    reveal(exactly);
    let (few, all) = (
        seq![key] + seq!["at"@, "via"@, "written"@],
        seq![key, "of"@] + seq!["at"@, "via"@, "written"@],
    );
    assert(all[0] == key && all[2] == "at"@ && all[3] == "via"@ && all[4] == "written"@);
    assert forall|name: Text| few.contains(name) implies #[trigger] all.contains(name) by {
        let i = choose|i: int| 0 <= i < few.len() && few[i] == name;
        assert(few[0] == key && few[1] == "at"@ && few[2] == "via"@ && few[3] == "written"@);
    }
}

} // verus!

/// Whether a term is the column of the row by this name, and nothing more.
#[verus_spec(r =>
    ensures
        r ==> is_itself(of.formal(), name@),
)]
pub(super) fn is_column_itself(of: &Term, name: &str) -> bool {
    let of = of.draft();
    let key = if under(of, "field").is_some() {
        "field"
    } else {
        "held"
    };
    let Some(read) = under(of, key) else {
        return false;
    };
    let Is::Str(text) = &read.kind else {
        return false;
    };
    if name.is_empty() || text.as_str() != name || !has_this_alone(of, key) || !has_its_place(of) {
        return false;
    }
    proof! {
        reveal(only);
        lemma_itself(json(*of), key@, name@);
    }
    true
}

/// Whether the keys of a value are this one and those of its place.
#[verus_spec(r =>
    ensures
        r ==> exactly(json(*of), seq![key@] + seq!["at"@, "via"@, "written"@]),
)]
fn has_this_alone(of: &Json, key: &str) -> bool {
    let Is::Object(members) = &of.kind else {
        return false;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members@.len(),
            forall|k: int| 0 <= k < i ==> is_this_or_place((#[trigger] members@[k]).0@, key@),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let name = members[i].0.as_str();
        if name != key && name != "at" && name != "via" && name != "written" {
            return false;
        }
        i += 1;
    }
    proof! {
        reveal(exactly);
        let all = seq![key@] + seq!["at"@, "via"@, "written"@];
        assert(all[0] == key@ && all[1] == "at"@ && all[2] == "via"@ && all[3] == "written"@);
        let j = json(*of);
        assert forall|k: int| 0 <= k < j->Object_0.len() implies all.contains(
            (#[trigger] j->Object_0[k]).0,
        ) by {
            assert(is_this_or_place(members@[k].0@, key@));
        }
    }
    true
}

verus! {

/// Whether a key is this one, or one that says a place.
spec fn is_this_or_place(name: Text, key: Text) -> bool {
    name == key || name == "at"@ || name == "via"@ || name == "written"@
}

} // verus!

/// Whether a term that is a constant is written as a module can hold it. Every
/// constant that a lowering writes is; a box stands for a call of another.
#[verus_spec(r =>
    ensures
        r ==> is_own(of.formal()),
)]
pub(super) fn is_kept(of: &Term) -> bool {
    let of = of.draft();
    let Some(value) = under(of, "const") else {
        return true;
    };
    if !has_only_these(of) || !has_its_place(of) {
        return false;
    }
    let read = match under(of, "type") {
        None => true,
        Some(kind) => is_read(value, kind),
    };
    proof! {
        if read {
            let j = json(*of);
            let keys = keys_of();
            reveal(only);
            reveal(form::constant);
            assert(keys + seq!["at"@, "via"@, "written"@] =~= seq![
                "const"@,
                "type"@,
                "from"@,
                "at"@,
                "via"@,
                "written"@,
            ]);
            lemma_own(j);
        }
    }
    read
}

/// Whether the keys of a value are those of a constant and its place.
#[verus_spec(r =>
    ensures
        r ==> exactly(json(*of), keys_of() + seq!["at"@, "via"@, "written"@]),
        r ==> get(json(*of), "from"@) is None,
)]
fn has_only_these(of: &Json) -> bool {
    let Is::Object(members) = &of.kind else {
        return false;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members@.len(),
            forall|k: int| 0 <= k < i ==> is_key((#[trigger] members@[k]).0@),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let name = members[i].0.as_str();
        if name != "const" && name != "type" && name != "at" && name != "via" && name != "written" {
            return false;
        }
        i += 1;
    }
    let without = under(of, "from").is_none();
    proof! {
        reveal(exactly);
        let all = keys_of() + seq!["at"@, "via"@, "written"@];
        assert(all[0] == "const"@ && all[1] == "type"@ && all[3] == "at"@ && all[4] == "via"@
            && all[5] == "written"@);
        let j = json(*of);
        assert forall|k: int| 0 <= k < j->Object_0.len() implies all.contains(
            (#[trigger] j->Object_0[k]).0,
        ) by {
            assert(is_key(members@[k].0@));
        }
    }
    without
}

verus! {

/// Whether a key is one that a constant with its place has.
spec fn is_key(name: Text) -> bool {
    name == "const"@ || name == "type"@ || name == "at"@ || name == "via"@ || name == "written"@
}

} // verus!

/// Whether what says where a part is, is written as a module has it.
#[verus_spec(r =>
    ensures
        r ==> (get(json(*of), "at"@) matches Some(at) ==> is_span(at)),
        r ==> (get(json(*of), "via"@) matches Some(via) ==> is_via(via)),
        r ==> (get(json(*of), "written"@) matches Some(written) ==> written is Str),
)]
fn has_its_place(of: &Json) -> bool {
    let at = match under(of, "at") {
        None => true,
        Some(at) => is_place(at),
    };
    let via = match under(of, "via") {
        None => true,
        Some(via) => are_steps(via),
    };
    let written = match under(of, "written") {
        None => true,
        Some(written) => matches!(written.kind, Is::Str(_)),
    };
    at && via && written
}

/// Whether a value is two whole numbers from 0.
#[verus_spec(r =>
    ensures
        r ==> is_span(json(*of)),
)]
fn is_place(of: &Json) -> bool {
    match &of.kind {
        Is::List(ends) => ends.len() == 2 && is_natural(&ends[0]) && is_natural(&ends[1]),
        _ => false,
    }
}

/// Whether a value is a whole number from 0.
#[verus_spec(r =>
    ensures
        r ==> form::natural(json(*of)) is Some,
)]
fn is_natural(of: &Json) -> bool {
    match of.kind {
        Is::Int(n) => n >= 0,
        _ => false,
    }
}

/// Whether a value is a list of expansions, each with its name.
#[verus_spec(r =>
    ensures
        r ==> is_via(json(*of)),
)]
fn are_steps(of: &Json) -> bool {
    let Is::List(steps) = &of.kind else {
        return false;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            forall|k: int| 0 <= k < i ==> is_a_step(json(#[trigger] steps@[k])),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        if !is_step(&steps[i]) {
            return false;
        }
        i += 1;
    }
    proof! {
        let all = json(*of)->List_0;
        assert forall|k: int| 0 <= k < all.len() implies is_a_step(#[trigger] all[k]) by {
            assert(all[k] == json(steps@[k]));
        }
    }
    true
}

verus! {

/// Whether a value is one expansion.
spec fn is_a_step(j: formal::Json) -> bool {
    exactly(j, seq!["name"@, "at"@, "definition"@]) && form::need(
        j,
        "name"@,
        |v: formal::Json| form::a_name(v),
    ) is Some
}

} // verus!

/// Whether a value is one expansion.
#[verus_spec(r =>
    ensures
        r ==> is_a_step(json(*of)),
)]
fn is_step(of: &Json) -> bool {
    let Is::Object(members) = &of.kind else {
        return false;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members@.len(),
            forall|k: int| 0 <= k < i ==> {
                let name = (#[trigger] members@[k]).0@;
                name == "name"@ || name == "at"@ || name == "definition"@
            },
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let name = members[i].0.as_str();
        if name != "name" && name != "at" && name != "definition" {
            return false;
        }
        i += 1;
    }
    proof! {
        reveal(exactly);
        let all = seq!["name"@, "at"@, "definition"@];
        assert(all[0] == "name"@ && all[1] == "at"@ && all[2] == "definition"@);
        let j = json(*of);
        assert forall|k: int| 0 <= k < j->Object_0.len() implies all.contains(
            (#[trigger] j->Object_0[k]).0,
        ) by {
            assert(j->Object_0[k].0 == members@[k].0@);
        }
    }
    match under(of, "name") {
        Some(Json {
            kind: Is::Str(name),
            ..
        }) => !name.is_empty(),
        _ => false,
    }
}

/// Whether a constant can be read as the type that is written beside it. No
/// address is: KQL has none.
#[verus_spec(r =>
    ensures
        r ==> forall|j: formal::Json|
            get(j, "const"@) == Some(json(*value)) && get(j, "type"@) == Some(json(*kind))
                ==> #[trigger] constant(j) is Some,
)]
fn is_read(value: &Json, kind: &Json) -> bool {
    proof! {
        reveal(form::constant);
        letters!["time" "duration" "ip" "real"];
        assert("time"@[0] != "real"@[0] && "time"@[0] != "duration"@[0]);
        assert("duration"@[0] != "real"@[0] && "ip"@[0] != "real"@[0]);
    }
    let Is::Str(kind) = &kind.kind else {
        return false;
    };
    let kind = kind.as_str();
    match &value.kind {
        Is::Str(text) => {
            (kind == "time" && time(text).is_some())
                || (kind == "duration" && duration(text).is_some())
        }
        Is::Real(_) => kind == "real",
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use opentide_mir::read_text;

    use super::is_kept;
    use crate::form::Term;

    #[test]
    fn a_constant_is_written_as_a_module_can_hold_it() {
        for (text, kept) in [
            (r#"{"field": "a"}"#, true),
            (r#"{"const": 5}"#, true),
            (
                r#"{"const": [1, null], "at": [0, 3], "written": "x"}"#,
                true,
            ),
            (r#"{"const": "PT1H", "type": "duration"}"#, false),
            (r#"{"const": "1h", "type": "duration"}"#, true),
            (r#"{"const": "2024-01-01T00:00:00Z", "type": "time"}"#, true),
            (r#"{"const": 1.5, "type": "real"}"#, true),
            (r#"{"const": "1h", "type": "span"}"#, false),
            (r#"{"const": 5, "type": 6}"#, false),
            (r#"{"const": 5, "of": 6}"#, false),
            (r#"{"const": 5, "from": 6}"#, false),
            (r#"{"const": 5, "at": [0, -1]}"#, false),
            (r#"{"const": 5, "at": [0]}"#, false),
            (r#"{"const": 5, "at": 0}"#, false),
            (r#"{"const": 5, "at": ["a", 1]}"#, false),
            (r#"{"const": 5, "written": 1}"#, false),
            (
                r#"{"const": 5, "via": [{"name": "f", "at": [0, 1]}]}"#,
                true,
            ),
            (r#"{"const": 5, "via": [{"name": "f", "to": 1}]}"#, false),
            (r#"{"const": 5, "via": [{"name": ""}]}"#, false),
            (r#"{"const": 5, "via": [{"at": [0, 1]}]}"#, false),
            (r#"{"const": 5, "via": [1]}"#, false),
            (r#"{"const": 5, "via": 1}"#, false),
        ] {
            let term = Term::from_json(read_text(text).expect(text));
            assert_eq!(is_kept(&term), kept, "{text}");
        }
    }
}
