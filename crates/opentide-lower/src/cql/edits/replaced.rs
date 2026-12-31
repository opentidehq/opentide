//! `replace()`: each match of an expression in a text replaced by another text.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, group_text, rewritten, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, comes_out, lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls,
    lemma_option,
};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, put_in, says_term};
use crate::placed::plain_term;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::Dialect;

#[cfg(verus_keep_ghost)]
use super::super::captures::lemma_case_asked;
use super::super::given::Named;
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::{
    groups_that_match, plain_replacement, replace_flags, replace_given, replace_of, sure_groups,
    written_of, written_or,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::field_value;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    Asked, all_flags, args_of, argument, field, open_name, other, regex_case, starts_insensitive,
};
use super::super::patterns::{Regexp, after_insensitive, regexp};
#[cfg(verus_keep_ghost)]
use super::super::patterns::{open_case, reads};
#[cfg(verus_keep_ghost)]
use super::super::seen::{lemma_field_seen, lemma_seen, one_string};
use super::super::steps::given;
use super::super::times::field_or;
use super::super::{Columns, Lowerer};

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a call replaces by an expression.
spec fn asks_new(j: formal::Json, case: Choice<Case>, flags: Text) -> bool {
    &&& get(j, "dialect"@) == Some(Dialect::Java.formal())
    &&& get(j, "case"@) == Some(case.formal())
    &&& get(j, "flags"@) == if flags.len() == 0 {
        None
    } else {
        Some(formal::Json::Str(flags))
    }
    &&& get(j, "first"@) is None
}

/// The options that are written one after another are those of such a call.
proof fn lemma_asked(parts: Seq<formal::Json>, args: formal::Json, case: Choice<Case>, flags: Text)
    requires
        parts.len() == 4,
        parts[0] == call_json("replace"@, args),
        put_in(parts[0], "dialect"@, Dialect::Java.formal(), parts[1]),
        put_in(parts[1], "case"@, case.formal(), parts[2]),
        if flags.len() == 0 {
            parts[3] == parts[2]
        } else {
            put_in(parts[2], "flags"@, formal::Json::Str(flags), parts[3])
        },
    ensures
        calls(parts[3], "replace"@, args),
        asks_new(parts[3], case, flags),
{
    letters!["call" "args" "lists" "field" "const" "dialect" "case" "flags" "first"];
    let name = "replace"@;
    lemma_calls(name, args);
    lemma_option(parts[0], name, args, "dialect"@, Dialect::Java.formal(), parts[1]);
    lemma_option(parts[1], name, args, "case"@, case.formal(), parts[2]);
    if flags.len() > 0 {
        lemma_option(parts[2], name, args, "flags"@, formal::Json::Str(flags), parts[3]);
    }
}

/// The function that such a call is.
spec fn new_function(case: means::Choice<Case>, flags: Text) -> means::Function {
    means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Java), flags)),
        case,
        first: means::Choice::Set(false),
    }
}

/// It is read as that.
proof fn lemma_new_read(
    j: formal::Json,
    args: formal::Json,
    case: Choice<Case>,
    flags: Text,
    deep: nat,
    f: means::Function,
)
    requires
        calls(j, "replace"@, args),
        asks_new(j, case, flags),
        forall|i: int| 0 <= i < flags.len() ==> (#[trigger] flags[i] == 's' || flags[i] == 'm'),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f is Replace,
        f == new_function(f->Replace_case, flags),
        form::option::<Case>(case.formal()) == Some(f->Replace_case),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "dialect" "case" "flags" "first"];
    reveal(form::function_form);
    reveal(form::replace_form);
    Dialect::Java.lemma_reads();
    if flags.len() == 0 {
        assert(flags =~= Seq::empty());
    }
}

/// What it gives for one value.
spec fn made_new(v: Value, pattern: Text, flags: Text, case: Case, new: Text) -> Value {
    match as_text(v) {
        Some(s) => match regex_matches(Dialect::Java, pattern, flags, case, Asks::Groups, s) {
            Some(of) => Value::Str(rewritten(s, of, new, 0, false)),
            None => Value::Missing,
        },
        None => Value::Missing,
    }
}

/// The call gives that.
proof fn lemma_new_comes(
    e: Env,
    f: means::Function,
    flags: Text,
    v: Value,
    pattern: Text,
    new: Text,
)
    requires
        f is Replace,
        f == new_function(f->Replace_case, flags),
        one_string(v),
    ensures
        comes_out(
            e,
            f,
            seq![v, Value::Str(pattern), Value::Str(new)],
            made_new(v, pattern, flags, taken(e, f->Replace_case), new),
        ),
{
    let values = seq![v, Value::Str(pattern), Value::Str(new)];
    let to = made_new(v, pattern, flags, taken(e, f->Replace_case), new);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(to) by {
        reveal(call);
        let args = values.map_values(|v: Value| one(v));
        assert(args =~= values);
        if v is Missing {
            assert(args[0] is Missing);
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
            assert(!some_list(args, 0));
            reveal(function);
            assert(group_text(as_text(args[0])) == as_text(v)->0);
            assert(group_text(as_text(args[1])) == pattern);
            assert(group_text(as_text(args[2])) == new);
        }
    }
}

/// Such a call is worth what the meaning says.
proof fn lemma_new_worth(
    q: Asked,
    w: World,
    s: Scope,
    r: Term,
    of: Seq<Term>,
    letters: Choice<Case>,
    re: Regexp,
    v: Value,
    pattern: Text,
    flags: Text,
    new: Text,
)
    requires
        calls(r.formal(), "replace"@, each(of)),
        asks_new(r.formal(), letters, re.flags@),
        if re.insensitive {
            open_case(open_name("regex_case"@), letters)
        } else {
            letters.formal() == Case::Exact.formal()
        },
        q.env == w.env,
        of.len() == 3,
        worth(w, of[0], s, v),
        worth(w, of[1], s, Value::Str(re.pattern@)),
        worth(w, of[2], s, Value::Str(new)),
        one_string(v),
        reads(re, pattern, flags),
    ensures
        replace_of(q, pattern, new, flags, v) is Some,
        worth(w, r, s, replace_of(q, pattern, new, flags, v)->0),
{
    let to = replace_of(q, pattern, new, flags, v)->0;
    let values = seq![v, Value::Str(re.pattern@), Value::Str(new)];
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        s,
        to,
    ) by {
        let deep = lemma_called(r.formal(), "replace"@, each(of), x);
        let f = x->Call_0;
        lemma_new_read(r.formal(), each(of), letters, re.flags@, deep, f);
        lemma_case_asked(q, re, pattern, flags, letters, f->Replace_case);
        lemma_new_comes(w.env, f, re.flags@, v, re.pattern@, new);
        assert(made_new(v, re.pattern@, re.flags@, taken(w.env, f->Replace_case), new) == to);
        assert forall|i: int| 0 <= i < of.len() implies worth(
            w,
            #[trigger] of[i],
            s,
            values[i],
        ) by {}
        lemma_arguments_give(w, of, x->Call_1, s, values);
        lemma_call_gives(w, f, x->Call_1, s, values, to);
    }
}

/// What a call writes for each match.
#[verifier::opaque]
spec fn new_of(args: Seq<(Text, Arg)>) -> Option<Text> {
    if argument(args, "with"@) is Some {
        if argument(args, "replacement"@) is Some {
            None
        } else {
            written_of(args, "with"@)
        }
    } else {
        written_or(args, "replacement"@, Seq::empty())
    }
}

/// The pattern, what is written for a match and the flags, where a call writes them.
#[verifier::opaque]
spec fn wrote(args: Seq<(Text, Arg)>) -> Option<(Text, Text, Text)> {
    match (written_of(args, "regex"@), new_of(args), written_or(args, "flags"@, "m"@)) {
        (Some(pattern), Some(new), Some(flags)) => Some((pattern, new, flags)),
        _ => None,
    }
}

/// Whether a call has a meaning by them.
#[verifier::opaque]
spec fn is_said(pattern: Text, new: Text, flags: Text) -> bool {
    plain_replacement(new, groups_that_match(pattern)) && replace_flags(flags)
}

/// Those by which a call has a meaning.
spec fn replaces(args: Seq<(Text, Arg)>) -> Option<(Text, Text, Text)> {
    match wrote(args) {
        Some((pattern, new, flags)) => if is_said(pattern, new, flags) {
            Some((pattern, new, flags))
        } else {
            None
        },
        None => None,
    }
}

/// The meaning of `replace()`, in these words.
#[verifier::opaque]
pub(in crate::cql) closed spec fn replaced_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<
    Value,
> {
    match (replaces(args), field_value(q, args, "field"@, "@rawstring"@)) {
        (Some((pattern, new, flags)), Some(v)) => replace_of(q, pattern, new, flags, v),
        _ => None,
    }
}

/// It is the meaning.
pub(in crate::cql) proof fn lemma_replaced_given(q: Asked, args: Seq<(Text, Arg)>)
    ensures
        replaced_given(q, args) == replace_given(q, args),
{
    hide(replace_of);
    hide(groups_that_match);
    hide(plain_replacement);
    hide(replace_flags);
    hide(written_of);
    hide(written_or);
    hide(field_value);
    reveal(replaced_given);
    reveal(wrote);
    reveal(is_said);
    reveal(new_of);
}

} // verus!

/// The groups of a pattern that every match has.
#[verus_spec(r =>
    ensures
        r == groups_that_match(pattern@),
)]
fn sure(pattern: &str) -> usize {
    let s = characters(pattern);
    let s = s.as_slice();
    let mut i = after_insensitive(s);
    let mut classes = 0_usize;
    let mut count = 0_usize;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(s@.skip(i as int) == if starts_insensitive(pattern@) { pattern@.skip(4) } else { pattern@ });
    }
    proof_decl! { let ghost from = i; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s@ == pattern@,
            from <= i <= s@.len(),
            classes <= i,
            count <= i,
            groups_that_match(pattern@) == (match sure_groups(s@.skip(from as int), 0, 0) { Some(n) => n, None => 0 }),
            sure_groups(s@.skip(from as int), 0, 0) == sure_groups(s@.skip(i as int), classes as nat, count as nat),
        decreases s@.len() - i
    ))]
    while i < s.len() {
        let c = s[i];
        let left = s.len() - i;
        proof_decl! { let ghost now = s@.skip(i as int); }
        proof! {
            assert(now[0] == c);
            assert(now.skip(1) =~= s@.skip(i + 1));
            if left > 1 {
                assert(now[1] == s@[i + 1]);
                assert(now.skip(2) =~= s@.skip(i + 2));
            }
            if left > 2 { assert(now[2] == s@[i + 2]); }
            if left > 3 { assert(now[3] == s@[i + 3]); }
        }
        if c == '\\' {
            if left == 1 || s[i + 1] == 'Q' {
                return 0;
            }
            i += 2;
            continue;
        }
        if c == '[' {
            classes += 1;
        } else if classes > 0 {
            if c == ']' {
                classes -= 1;
            }
        } else if c == '|' {
            return 0;
        } else if c == ')' {
            if left > 1 && (s[i + 1] == '?' || s[i + 1] == '*' || s[i + 1] == '{') {
                return 0;
            }
        } else if c == '(' {
            if left > 1 && s[i + 1] == '?' {
                if left > 2 && s[i + 2] == ':' {
                } else if left > 3 && s[i + 2] == '<' && s[i + 3] != '=' && s[i + 3] != '!' {
                    count += 1;
                } else {
                    return 0;
                }
            } else {
                count += 1;
            }
        }
        i += 1;
    }
    proof! { assert(s@.skip(i as int) =~= Seq::empty()); }
    count
}

/// Whether a replacement says the same in Java's syntax and in the module's.
#[verus_spec(r =>
    ensures
        r == plain_replacement(new@, groups as nat),
)]
fn is_plain(new: &str, groups: usize) -> bool {
    let s = characters(new);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s@ == new@,
            i <= s@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] new@[j] != '\\',
            forall|j: int| 0 <= j < i && #[trigger] new@[j] == '$' ==> (j + 1 < new@.len() && '0' <= new@[j + 1]
                <= '9' && new@[j + 1] as int - 48 <= groups && !(j + 2 < new@.len() && '0' <= new@[j + 2] <= '9')),
        decreases s@.len() - i
    ))]
    while i < s.len() {
        let c = s[i];
        if c == '\\' {
            proof! { assert(new@[i as int] == '\\'); assert(new@.contains('\\')); }
            return false;
        }
        if c == '$' {
            let left = s.len() - i;
            proof! { assert(new@[i as int] == '$'); }
            if left < 2 {
                return false;
            }
            match digit(s[i + 1]) {
                Some(n) if n <= groups => {}
                _ => return false,
            }
            if left > 2 && digit(s[i + 2]).is_some() {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// A digit's number.
#[verus_spec(r =>
    ensures
        r == if '0' <= c <= '9' { Some((c as int - 48) as usize) } else { None },
)]
#[expect(clippy::manual_range_contains, reason = "Verus reads the comparisons")]
fn digit(c: char) -> Option<usize> {
    if '0' <= c && c <= '9' {
        Some((c as u32 - 48) as usize)
    } else {
        None
    }
}

/// Whether the flags are of those that `replace()` has.
#[verus_spec(r => ensures r == replace_flags(flags@))]
fn has_flags(flags: &str) -> bool {
    let s = characters(flags);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s@ == flags@,
            i <= s@.len(),
            replace_flags(flags@.take(i as int)),
        decreases s@.len() - i
    ))]
    while i < s.len() {
        let c = s[i];
        proof! {
            assert(flags@[i as int] == c);
            assert(flags@.take(i + 1) =~= flags@.take(i as int).push(c));
        }
        if !(c == 'd' || c == 'i' || c == 'm') {
            return false;
        }
        i += 1;
    }
    proof! { assert(flags@.take(i as int) =~= flags@); }
    true
}

/// What a parameter writes, or what it is when it is left out.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> written_or(args_of(*call), name@, left_out@) == Some(t@),
        r is None ==> written_or(args_of(*call), name@, left_out@) is None,
)]
fn text_or(call: &Call, name: &str, left_out: &str) -> Option<String> {
    match given(call, name) {
        None => Some(left_out.to_owned()),
        Some(arg) => arg.literal(),
    }
}

/// What a call writes for each match.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> new_of(args_of(*call)) == Some(t@),
        r is None ==> new_of(args_of(*call)) is None,
)]
fn new_text(call: &Call) -> Option<String> {
    proof! {
        reveal(new_of);
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
    }
    match given(call, "with") {
        Some(with) => match given(call, "replacement") {
            Some(_) => None,
            None => with.literal(),
        },
        None => text_or(call, "replacement", ""),
    }
}

/// The pattern, what is written for a match and the flags, where a call writes them.
#[verus_spec(r =>
    ensures
        r matches Some((pattern, new, flags)) ==> wrote(args_of(*call)) == Some((pattern@, new@, flags@)),
        r is None ==> wrote(args_of(*call)) is None,
)]
fn writes(call: &Call) -> Option<(String, String, String)> {
    proof! { reveal(wrote); }
    let pattern = match given(call, "regex") {
        Some(arg) => arg.literal(),
        None => None,
    };
    let (Some(pattern), Some(new), Some(flags)) =
        (pattern, new_text(call), text_or(call, "flags", "m"))
    else {
        return None;
    };
    Some((pattern, new, flags))
}

/// Whether a call has a meaning by them.
#[verus_spec(r =>
    ensures
        r == is_said(pattern@, new@, flags@),
        r ==> super::super::meaning::known_flags(flags@),
)]
fn has_meaning(pattern: &str, new: &str, flags: &str) -> bool {
    proof! {
        reveal(is_said);
        if replace_flags(flags@) {
            assert forall|i: int| 0 <= i < flags@.len() implies ({
                let c = #[trigger] flags@[i];
                c == 'i' || c == 'm' || c == 'd' || c == 'g' || c == 'F'
            }) by {}
        }
    }
    is_plain(new, sure(pattern)) && has_flags(flags)
}

/// The expression of a call and what it writes for each match, where the call has a
/// meaning by them and a module has the expression.
#[verus_spec(r =>
    ensures
        r matches Some((re, new)) ==> (replaces(args_of(*call)) matches Some((pattern, to, flags)) && to == new@ && reads(re, pattern, flags)),
        r is None ==> (replaces(args_of(*call)) matches Some((pattern, to, flags)) ==> super::super::meaning::read_pattern(pattern) is None),
)]
fn replacing(call: &Call) -> Option<(Regexp, String)> {
    let (pattern, new, flags) = writes(call)?;
    if !has_meaning(pattern.as_str(), new.as_str(), flags.as_str()) {
        return None;
    }
    let re = regexp(pattern.as_str(), flags.as_str())?;
    Some((re, new))
}

#[verus_verify]
impl Lowerer<'_> {
    /// A value's text with each match replaced.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value, pattern: Text, flags: Text|
                #![trigger q.env, worth(w, read, s, v), reads(*re, pattern, flags)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) && reads(*re, pattern, flags) ==>
                    (replace_of(q, pattern, new@, flags, v) matches Some(x) && worth(w, r, s, x)),
    )]
    fn rewrite(&self, read: Term, re: &Regexp, new: &str, at: ByteSpan) -> Term {
        let case = self.case(re.insensitive, "regex_case");
        let what = Term::text(re.pattern.as_str());
        let by = Term::text(new);
        proof_decl! { let ghost (a, b) = (what, by); }
        let what = plain_term(&self.s, what, at);
        let by = plain_term(&self.s, by, at);
        let args = vec![read, what, by];
        proof_decl! { let ghost (letters, given) = (case, args@); }
        let first = Term::call("replace", args);
        proof_decl! { let ghost x = first.formal(); }
        let second = first.with("dialect", Dialect::Java);
        proof_decl! { let ghost y = second.formal(); }
        let third = second.with("case", case);
        proof_decl! { let ghost z = third.formal(); }
        let r = if re.flags.is_empty() {
            third
        } else {
            third.with("flags", re.flags)
        };
        proof! {
            lemma_asked(seq![x, y, z, r.formal()], each(given), letters, re.flags@);
            assert forall|q: Asked, w: World, s: Scope, v: Value, pattern: Text, flags: Text|
                #![trigger q.env, worth(w, read, s, v), reads(*re, pattern, flags)]
                q.env == w.env && worth(w, read, s, v) && one_string(v) && reads(*re, pattern, flags) implies
                    (replace_of(q, pattern, new@, flags, v) matches Some(x) && worth(w, r, s, x)) by {
                lemma_text_worth(w, a, s, re.pattern@);
                lemma_text_worth(w, b, s, new@);
                assert(worth(w, given[1], s, Value::Str(re.pattern@)));
                assert(worth(w, given[2], s, Value::Str(new@)));
                lemma_new_worth(q, w, s, r, given, letters, *re, v, pattern, flags, new@);
            }
        }
        r
    }

    /// `replace()`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match replaced_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(in crate::cql) fn replace(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        proof! { reveal(replaced_given); }
        let Some((re, new)) = replacing(call) else {
            return boxed;
        };
        let (name, hedged) = match field_or(call, "field", "@rawstring") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.read(name.as_str(), cols, written).0;
        proof_decl! { let ghost tested = read; }
        let made = self.rewrite(read, &re, new.as_str(), call.at);
        let built = crate::placed::term(&self.s, made, call.at);
        proof_decl! { let ghost (first, part, other_box) = (made, built, boxed); }
        let r = self.hedged(built, hedged, boxed, cols, call.at);
        proof! {
            let (pattern, to, flags) = replaces(args_of(*call))->0;
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, other_box, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, other_box, s, v0) implies worth(w, r, s,
                    match replaced_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let f = field(q, name@);
                    assert(worth(w, tested, s, f));
                    assert(reads(re, pattern, flags));
                    let v = replace_of(q, pattern, new@, flags, f)->0;
                    assert(worth(w, first, s, v));
                    assert(worth(w, part, s, v));
                }
            }
        }
        r
    }
}
