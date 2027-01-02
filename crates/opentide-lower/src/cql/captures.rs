//! The columns that the named groups of a regular expression add.
//!
//! What is proved: each has the value that `meaning`'s `captures` says its group takes,
//! wherever the row is seen, also where the expression is a box, and that value is one
//! that a field may hold.
#[cfg(verus_keep_ghost)]
use super::meaning::captures::{named_event, said_group};
#[cfg(verus_keep_ghost)]
use super::meaning::read_pattern;
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::told::{answer, lemma_constant_worth};
use opentide_core::ByteSpan;
use opentide_cql::reading::{Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{arg_written, misfits};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, RunId, Scope, Site, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, numbered_group, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, CaptureGroup};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
use crate::form::{Argument, Boxed, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Predicate};
#[cfg(verus_keep_ghost)]
use crate::form::{Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, argument_says, box_says, call_json, cases_say, each, put_in, says, says_term,
};
use crate::placed::{literal, plain_term, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::fields::{lemma_any_value, lemma_open_option};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_form_box_gives;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names as Plans, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_text_worth, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{Depends, Dialect, OnFailure, Repeats};

use super::filter::{Cond, RAW};
#[cfg(verus_keep_ghost)]
use super::flow;
#[cfg(verus_keep_ghost)]
use super::flow::bridge::{lemma_fit_sees, lemma_worth_there};
#[cfg(verus_keep_ghost)]
use super::flow::columns::settled;
#[cfg(verus_keep_ghost)]
use super::flow::filters::captures_fit;
#[cfg(verus_keep_ghost)]
use super::flow::{Says, Shape, asked, fit, holds_field, sound, vendors};
use super::given::is_ticked;
#[cfg(verus_keep_ghost)]
use super::meaning::captures::{
    boxed_groups, first_group, free_group, free_groups_of, groups_named, groups_of, regex_groups,
    spelled_or, unsaid_group,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, Layout, all_flags, args_of, argument, field, field_of, form_args, found,
    known_flags, literal as literal_text, literal_of, open_name, regex_case, regex_said,
};
use super::passing::turned_on;
#[cfg(verus_keep_ghost)]
use super::passing::{flag_unsaid, leaves, lemma_binds, lemma_misfit, passes_as};
use super::patterns::{Regexp, regexp};
#[cfg(verus_keep_ghost)]
use super::patterns::{open_case, reads, two_cases};
#[cfg(verus_keep_ghost)]
use super::seen::{Place, lemma_answer_one_string, lemma_field_seen, lemma_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::stages::read::filters::Captures;
#[cfg(verus_keep_ghost)]
use super::steps::calls::json_read::lemma_flat_answer;
use super::steps::given;
use super::{Columns, Event, Lowerer};
#[cfg(verus_keep_ghost)]
use super::{lemma_columns_of, lemma_event_kept};
#[cfg(verus_keep_ghost)]
use crate::told::{argument_gives, lemma_box_gives};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;

verus! {

/// Whether an argument of a box has this value: a named term's, or the whole row.
pub(super) open spec fn told_value(w: World, of: Argument, s: Scope, v: Value) -> bool {
    (of matches Argument::Named(_, t) && worth(w, t, s, v)) || (of is Row && v == Value::Map(
        visible(s.row),
    ))
}

// ---- What is said of the columns
/// Whether a term has a value, one that a field may hold, wherever a row is seen.
pub(super) open spec fn has_there(of: Place, t: Term, says: Says) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        of.sees(q, w, s) ==> worth(w, t, s, says(q)) && settled(says(q)) && one_string(says(q))
}

/// Whether columns are those of some groups, each with what its group takes.
pub(super) open spec fn takes_groups(
    of: Place,
    extracts: Seq<(String, Term)>,
    groups: Captures,
) -> bool {
    &&& extracts.len() == groups.len()
    &&& forall|i: int|
        0 <= i < groups.len() ==> (#[trigger] extracts[i]).0@ == groups[i].0 && has_there(
            of,
            extracts[i].1,
            groups[i].1,
        )
}

/// Such columns are what a stage may add to the rows of a flow.
pub(super) proof fn lemma_groups_fit(
    names: Plans,
    query: Text,
    cols: Layout,
    extracts: Seq<(String, Term)>,
    groups: Captures,
)
    requires
        forall|g: Ground| #[trigger] (names.given)(g) ==> vendors(g),
        takes_groups(Place { query, cols }, extracts, groups),
    ensures
        captures_fit(names, query, cols, extracts, groups),
{
    let of = Place { query, cols };
    assert forall|i: int| 0 <= i < groups.len() implies {
        &&& (#[trigger] extracts[i]).0@ == groups[i].0
        &&& super::flow::worth_there(names, query, cols, extracts[i].1, groups[i].1)
        &&& holds_field(names, query, cols, groups[i].1, false)
    } by {
        let says = groups[i].1;
        assert(has_there(of, extracts[i].1, says));
        lemma_worth_there(names, query, cols, extracts[i].1, says);
        assert forall|w: World, row: Record|
            #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
            has_plans(w, names) && sound(ground(w), query, cols, row) implies settled(
            says(asked(ground(w), query, cols, row)),
        ) && one_string(says(asked(ground(w), query, cols, row))) by {
            let here = Scope {
                row,
                ..Scope::empty(Site { run: RunId::Nth(0), way: Seq::empty() })
            };
            let s = Shape {
                query,
                cols,
                by: |g: Ground, a: Record, b: Record| true,
                also: |g: Ground, r: Record| true,
            };
            assert(fit(ground(w), s, row));
            lemma_fit_sees(w, names, s, row, here);
        }
    }
}

/// What stands behind some columns and what stands behind more of them stands behind both.
pub(super) proof fn lemma_more_groups(
    of: Place,
    some: Seq<(String, Term)>,
    more: Seq<(String, Term)>,
    first: Captures,
    then: Captures,
)
    requires
        takes_groups(of, some, first),
        takes_groups(of, more, then),
    ensures
        takes_groups(of, some + more, first + then),
{
    let (all, groups) = (some + more, first + then);
    assert forall|i: int| 0 <= i < groups.len() implies (#[trigger] all[i]).0@ == groups[i].0
        && has_there(of, all[i].1, groups[i].1) by {
        if i < first.len() {
            assert(all[i] == some[i]);
        } else {
            assert(all[i] == more[i - first.len()]);
        }
    }
}

// ---- A call of `capture`
/// Whether a call asks for a group of the first match of an expression.
pub(super) open(super) spec fn asks_group(
    j: formal::Json,
    pattern: Text,
    case: Choice<Case>,
    flags: Text,
    group: nat,
) -> bool {
    &&& get(j, "pattern"@) == Some(formal::Json::Str(pattern))
    &&& get(j, "dialect"@) == Some(Dialect::Java.formal())
    &&& get(j, "group"@) == Some(formal::Json::Int(group as int))
    &&& get(j, "case"@) == Some(case.formal())
    &&& get(j, "flags"@) == if flags.len() == 0 {
        None
    } else {
        Some(formal::Json::Str(flags))
    }
    &&& get(j, "no_match"@) is None
    &&& get(j, "all"@) is None
    &&& get(j, "max"@) is None
}

/// The options that are written one after another are those of such a call.
pub(super) proof fn lemma_asked(
    parts: Seq<formal::Json>,
    args: formal::Json,
    pattern: Text,
    case: Choice<Case>,
    flags: Text,
    group: u32,
)
    requires
        parts.len() == 6,
        parts[0] == call_json("capture"@, args),
        put_in(parts[0], "pattern"@, formal::Json::Str(pattern), parts[1]),
        put_in(parts[1], "dialect"@, Dialect::Java.formal(), parts[2]),
        put_in(parts[2], "group"@, group.formal(), parts[3]),
        put_in(parts[3], "case"@, case.formal(), parts[4]),
        if flags.len() == 0 {
            parts[5] == parts[4]
        } else {
            put_in(parts[4], "flags"@, formal::Json::Str(flags), parts[5])
        },
    ensures
        calls(parts[5], "capture"@, args),
        asks_group(parts[5], pattern, case, flags, group as nat),
{
    letters!["call" "args" "lists" "field" "const" "pattern" "dialect" "group" "case" "flags" "no_match" "all" "max"];
    let name = "capture"@;
    lemma_calls(name, args);
    lemma_option(parts[0], name, args, "pattern"@, formal::Json::Str(pattern), parts[1]);
    lemma_option(parts[1], name, args, "dialect"@, Dialect::Java.formal(), parts[2]);
    lemma_option(parts[2], name, args, "group"@, group.formal(), parts[3]);
    lemma_option(parts[3], name, args, "case"@, case.formal(), parts[4]);
    if flags.len() > 0 {
        lemma_option(parts[4], name, args, "flags"@, formal::Json::Str(flags), parts[5]);
    }
}

/// The function that such a call is.
pub(super) open(super) spec fn group_function(
    pattern: Text,
    case: means::Choice<Case>,
    flags: Text,
    group: nat,
) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(Dialect::Java),
        case,
        flags,
        group: Some(CaptureGroup::Number(group)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(false),
        max: None,
    }
}

/// It is read as that.
pub(super) proof fn lemma_group_read(
    j: formal::Json,
    args: formal::Json,
    pattern: Text,
    case: Choice<Case>,
    flags: Text,
    group: nat,
    deep: nat,
    f: means::Function,
)
    requires
        calls(j, "capture"@, args),
        asks_group(j, pattern, case, flags, group),
        forall|i: int| 0 <= i < flags.len() ==> (#[trigger] flags[i] == 's' || flags[i] == 'm'),
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f is Capture,
        f == group_function(pattern, f->Capture_case, flags, group),
        form::option::<Case>(case.formal()) == Some(f->Capture_case),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "pattern" "dialect" "case" "all" "flags" "group" "no_match" "max"];
    reveal(form::function_form);
    reveal(form::capture_form);
    Dialect::Java.lemma_reads();
    if flags.len() == 0 {
        assert(flags =~= Seq::empty());
    }
}

/// What it gives for one value.
pub(super) proof fn lemma_group_comes(
    e: Env,
    f: means::Function,
    group: nat,
    v: Value,
    given: Value,
)
    requires
        f is Capture,
        f == group_function(f->pattern, f->Capture_case, f->Capture_flags, group),
        given == (match as_text(v) {
            Some(s) => match regex_matches(
                Dialect::Java,
                f->pattern,
                f->Capture_flags,
                taken(e, f->Capture_case),
                Asks::First,
                s,
            ) {
                Some(of) => if of.len() > 0 {
                    match numbered_group(of[0], group) {
                        Some(t) => Value::Str(t),
                        None => Value::Missing,
                    }
                } else {
                    Value::Missing
                },
                None => Value::Missing,
            },
            None => Value::Missing,
        }),
    ensures
        comes_out(e, f, seq![v], given),
{
    reveal(call);
    lemma_one_is_settled(v);
    let values = seq![v];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(given) by {
        let args = values.map_values(|v: Value| one(v));
        assert(args =~= seq![one(v)]);
        assert(args[0] == one(v));
        crate::called::lemma_has_text(v);
        if one(v) is Missing {
            assert(some_missing(args));
        } else if one(v) is List {
            assert(some_list(args, 0));
        } else {
            reveal(function);
        }
    }
}

/// The letter case of an expression, in an environment, is the one its flags ask for.
pub(super) proof fn lemma_case_asked(
    q: Asked,
    re: Regexp,
    pattern: Text,
    flags: Text,
    letters: Choice<Case>,
    c: means::Choice<Case>,
)
    requires
        reads(re, pattern, flags),
        if re.insensitive {
            open_case(open_name("regex_case"@), letters)
        } else {
            letters.formal() == Case::Exact.formal()
        },
        form::option::<Case>(letters.formal()) == Some(c),
    ensures
        taken(q.env, c) == regex_case(q, all_flags(pattern, flags)),
{
    Case::Exact.lemma_reads();
    if re.insensitive {
        let why = choose|why: Unknown|
            why.name() == open_name("regex_case"@) && #[trigger] two_cases(why) == letters.formal();
        lemma_open_option(why, Case::Ascii, Case::Simple, c);
    }
}

/// Such a call is worth what the group takes from the value.
proof fn lemma_group_worth(
    q: Asked,
    w: World,
    s: Scope,
    r: Term,
    of: Term,
    letters: Choice<Case>,
    re: Regexp,
    group: u32,
    v: Value,
    pattern: Text,
    flags: Text,
)
    requires
        calls(r.formal(), "capture"@, each(seq![of])),
        asks_group(r.formal(), re.pattern@, letters, re.flags@, group as nat),
        if re.insensitive {
            open_case(open_name("regex_case"@), letters)
        } else {
            letters.formal() == Case::Exact.formal()
        },
        q.env == w.env,
        worth(w, of, s, v),
        reads(re, pattern, flags),
    ensures
        worth(w, r, s, first_group(q, v, pattern, flags, group as nat)),
{
    let to = first_group(q, v, pattern, flags, group as nat);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        s,
        to,
    ) by {
        let args = seq![of];
        let deep = lemma_called(r.formal(), "capture"@, each(args), x);
        let f = x->Call_0;
        lemma_group_read(
            r.formal(),
            each(args),
            re.pattern@,
            letters,
            re.flags@,
            group as nat,
            deep,
            f,
        );
        lemma_case_asked(q, re, pattern, flags, letters, f->Capture_case);
        lemma_group_comes(w.env, f, group as nat, v, to);
        crate::called::lemma_arguments_give(w, args, x->Call_1, s, seq![v]);
        crate::called::lemma_call_gives(w, f, x->Call_1, s, seq![v], to);
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// What a named group of an expression takes from a value.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value, pattern: Text, flags: Text|
                #![trigger q.env, worth(w, of, s, v), reads(*re, pattern, flags)]
                q.env == w.env && worth(w, of, s, v) && reads(*re, pattern, flags) ==>
                    worth(w, r, s, first_group(q, v, pattern, flags, group as nat)),
    )]
    fn capture(&self, of: Term, re: &Regexp, group: u32) -> Term {
        let case = self.case(re.insensitive, "regex_case");
        let args = vec![of];
        proof_decl! { let ghost (from, letters, given) = (of, case, args@); }
        let first = Term::call("capture", args);
        proof_decl! { let ghost a = first.formal(); }
        let second = first.with("pattern", re.pattern.as_str());
        proof_decl! { let ghost b = second.formal(); }
        let third = second.with("dialect", Dialect::Java);
        proof_decl! { let ghost c = third.formal(); }
        let fourth = third.with("group", group);
        proof_decl! { let ghost d = fourth.formal(); }
        let fifth = fourth.with("case", case);
        proof_decl! { let ghost e = fifth.formal(); }
        let r = if re.flags.is_empty() {
            fifth
        } else {
            fifth.with("flags", re.flags)
        };
        proof! {
            assert(given =~= seq![from]);
            lemma_asked(seq![a, b, c, d, e, r.formal()], each(given), re.pattern@, letters, re.flags@, group);
            assert forall|q: Asked, w: World, s: Scope, v: Value, pattern: Text, flags: Text|
                #![trigger q.env, worth(w, from, s, v), reads(*re, pattern, flags)]
                q.env == w.env && worth(w, from, s, v) && reads(*re, pattern, flags) implies
                    worth(w, r, s, first_group(q, v, pattern, flags, group as nat)) by {
                lemma_group_worth(q, w, s, r, from, letters, *re, group, v, pattern, flags);
            }
        }
        r
    }

    /// The columns an expression adds, from a value written anew for each.
    #[verus_spec(r =>
        with Ghost(place): Ghost<Place>, Ghost(says): Ghost<Says>, Ghost(pattern): Ghost<Text>, Ghost(flags): Ghost<Text>
        requires
            reads(*re, pattern, flags),
            forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) ==> worth(w, *of, s, says(q)),
        ensures
            takes_groups(place, r@, groups_of(pattern, flags, says)),
    )]
    pub(super) fn captures(&self, of: &Term, re: &Regexp, at: ByteSpan) -> Vec<(String, Term)> {
        proof_decl! { let ghost groups = groups_of(pattern, flags, says); }
        let mut r: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= re.groups@.len(),
                r@.len() == i,
                reads(*re, pattern, flags),
                groups == groups_of(pattern, flags, says),
                groups.len() == re.groups@.len(),
                forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) ==> worth(w, *of, s, says(q)),
                forall|j: int| 0 <= j < i ==> (#[trigger] r@[j]).0@ == groups[j].0 && has_there(place, r@[j].1, groups[j].1),
            decreases re.groups@.len() - i
        ))]
        while i < re.groups.len() {
            let from = term(&self.s, of.again(), at);
            proof_decl! { let ghost read = from; }
            let captured = self.capture(from, re, re.groups[i].1);
            proof_decl! { let ghost made = captured; }
            let placed = term(&self.s, captured, at);
            proof! {
                let n = groups_named(pattern)[i as int].1;
                assert(re.groups@[i as int].1 == n);
                assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                    worth(w, placed, s, groups[i as int].1(q)) && settled(groups[i as int].1(q)) && one_string(groups[i as int].1(q)) by {
                    lemma_seen(place, q, w, s);
                    assert(worth(w, *of, s, says(q)));
                    assert(worth(w, read, s, says(q)));
                    assert(worth(w, made, s, first_group(q, says(q), pattern, flags, n)));
                }
            }
            r.push((re.groups[i].0.clone(), placed));
            i += 1;
        }
        r
    }

    /// The columns of an expression that is looked for in the whole event. They come from
    /// the event's own `@rawstring` where it matches there.
    #[verus_spec(r =>
        with Ghost(pattern): Ghost<Text>, Ghost(flags): Ghost<Text>
        requires
            reads(*re, pattern, flags),
        ensures
            takes_groups(self.place(*cols), r@, free_groups_of(pattern, flags)),
    )]
    pub(super) fn free_captures(
        &self,
        re: &Regexp,
        cols: &Columns,
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        proof_decl! { let ghost groups = free_groups_of(pattern, flags); }
        let mut r: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= re.groups@.len(),
                r@.len() == i,
                reads(*re, pattern, flags),
                groups == free_groups_of(pattern, flags),
                groups.len() == re.groups@.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] r@[j]).0@ == groups[j].0 && has_there(self.place(*cols), r@[j].1, groups[j].1),
            decreases re.groups@.len() - i
        ))]
        while i < re.groups.len() {
            proof_decl! { let ghost n = groups_named(pattern)[i as int].1; }
            proof! { assert(re.groups@[i as int].1 == n); }
            proof_with! { Ghost(pattern), Ghost(flags) }
            let taken = self.free_capture(re, re.groups[i].1, cols, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                    worth(w, taken, s, groups[i as int].1(q)) && settled(groups[i as int].1(q)) && one_string(groups[i as int].1(q)) by {
                    assert(groups[i as int].1(q) == free_group(q, pattern, flags, n));
                }
            }
            r.push((re.groups[i].0.clone(), taken));
            i += 1;
        }
        r
    }

    /// What a group takes by LogScale's word.
    #[verus_spec(r =>
        with Ghost(pattern): Ghost<Text>, Ghost(flags): Ghost<Text>
        requires
            reads(*re, pattern, flags),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, said_group(q, pattern, flags, group as nat))
                && one_string(said_group(q, pattern, flags, group as nat)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn said_free_group(&self, re: &Regexp, group: u32, cols: &Columns, at: ByteSpan) -> Term {
        let raw_term = self.read(RAW, cols, at).0;
        let expression = term(&self.s, Term::text(&re.pattern), at);
        let loose = Term::constant(Constant::Bool(re.insensitive));
        proof_decl! { let ghost bare_loose = loose; }
        let loose = term(&self.s, loose, at);
        let number = Term::constant(Constant::Int(i64::from(group)));
        proof_decl! { let ghost bare_number = number; }
        let number = term(&self.s, number, at);
        let searched = self.searched_argument(cols, at);
        proof_decl! { let ghost (r_, e_, l_, n_, o_) = (raw_term, expression, loose, number, searched); }
        let args = vec![
            Argument::Named("text".to_owned(), raw_term),
            Argument::Named("pattern".to_owned(), expression),
            Argument::Named("insensitive".to_owned(), loose),
            Argument::Named("group".to_owned(), number),
            searched,
        ];
        proof_decl! { let ghost asked_ = args@; }
        let elsewhere = self.asked_of_event("a free-text group", args, at);
        proof_decl! { let ghost other = elsewhere; }
        proof! {
            lemma_event_kept(*cols);
            lemma_columns_of(cols.made.of(), RAW@);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, other, s, said_group(q, pattern, flags, group as nat))
                && one_string(said_group(q, pattern, flags, group as nat)) by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_field_seen(self.place(*cols), q, w, s, RAW@);
                let values = seq![
                    field(q, RAW@),
                    Value::Str(read_pattern(pattern)->0),
                    Value::Bool(all_flags(pattern, flags).contains('i')),
                    Value::Int(group as int),
                    named_event(q),
                ];
                assert(worth(w, r_, s, values[0]));
                lemma_text_worth(w, e_, s, re.pattern@);
                lemma_constant_worth(w, Constant::Bool(re.insensitive), bare_loose, s);
                lemma_constant_worth(w, Constant::Int(group as i64), bare_number, s);
                assert(worth(w, l_, s, values[2]));
                assert(worth(w, n_, s, values[3]));
                assert(told_value(w, asked_[0], s, values[0]));
                assert(told_value(w, asked_[1], s, values[1]));
                assert(told_value(w, asked_[2], s, values[2]));
                assert(told_value(w, asked_[3], s, values[3]));
                assert(told_value(w, o_, s, values[4]));
                assert(worth(w, other, s, one(answer(w.env, "a free-text group"@, values))));
            }
        }
        elsewhere
    }

    /// What one of its groups takes.
    #[verus_spec(r =>
        with Ghost(pattern): Ghost<Text>, Ghost(flags): Ghost<Text>
        requires
            reads(*re, pattern, flags),
        ensures
            has_there(self.place(*cols), r, |q: Asked| free_group(q, pattern, flags, group as nat)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn free_capture(&self, re: &Regexp, group: u32, cols: &Columns, at: ByteSpan) -> Term {
        proof_with! { Ghost(pattern), Ghost(flags) }
        let elsewhere = self.said_free_group(re, group, cols, at);
        proof_decl! { let ghost other = elsewhere; }
        proof! { lemma_columns_of(cols.made.of(), RAW@); }
        if matches!(cols.event, Event::Lost)
            || cols.made.contains(RAW)
            || cols.element(RAW).is_some()
        {
            return elsewhere;
        }
        let read = self.read(RAW, cols, at).0;
        proof_decl! { let ghost first = read; }
        let captured = self.capture(read, re, group);
        proof_decl! { let ghost took = captured; }
        let captured = term(&self.s, captured, at);
        proof_decl! { let ghost then = captured; }
        let again = self.read(RAW, cols, at).0;
        proof_decl! { let ghost second = again; }
        let test = self.regex_test(again, re, false);
        proof_decl! { let ghost asks = test; }
        let test = put(&self.s, test, at);
        proof_decl! { let ghost when = test; }
        let cases = vec![(test, captured)];
        proof_decl! { let ghost given = cases@; }
        let chosen = Term::choose(cases, Some(elsewhere));
        proof_decl! { let ghost both = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            assert(given =~= seq![(when, then)]);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies {
                let v = free_group(q, pattern, flags, group as nat);
                worth(w, r, s, v) && settled(v) && one_string(v)
            } by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_field_seen(self.place(*cols), q, w, s, RAW@);
                let raw = field(q, RAW@);
                let is = found(q, raw, pattern, flags);
                assert(worth(w, first, s, raw) && worth(w, second, s, raw));
                assert(worth(w, took, s, first_group(q, raw, pattern, flags, group as nat)));
                assert(worth(w, then, s, first_group(q, raw, pattern, flags, group as nat)));
                assert(true_when(w, asks, s, is));
                assert(true_when(w, when, s, is));
                lemma_either_case(w, both, given, other, when, then, s, is,
                    first_group(q, raw, pattern, flags, group as nat),
                    said_group(q, pattern, flags, group as nat));
            }
        }
        r
    }

    /// A call that LogScale answers from the values of its arguments, which may be the
    /// whole row.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, values: Seq<Value>|
                #![trigger worth(w, r, s, one(answer(w.env, name@, values)))]
                (has_plans(w, self.plans()) || admits(w.module, w.env) && crate::cql::seen::vendors(w.env))
                    && values.len() == args@.len() && args@.len() > 0 && (forall|i: int|
                    #![trigger args@[i]]
                    0 <= i < args@.len() ==> told_value(w, args@[i], s, values[i])) ==> worth(w, r, s, one(answer(w.env, name@, values))) && one_string(
                    one(answer(w.env, name@, values)),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn asked_of_event(&self, name: &str, args: Vec<Argument>, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = args@; }
        let mut of = Boxed::new(name, Why::Unsupported, args);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let made = Term::boxed(of);
        let r = term(&self.s, made, at);
        proof! {
            super::lemma_plans_vendors(*self);
            assert forall|w: World, s: Scope, values: Seq<Value>|
                #![trigger worth(w, r, s, one(answer(w.env, name@, values)))]
                (has_plans(w, self.plans()) || admits(w.module, w.env) && crate::cql::seen::vendors(w.env))
                    && values.len() == given.len() && given.len() > 0 && (forall|i: int|
                    #![trigger given[i]]
                    0 <= i < given.len() ==> told_value(w, given[i], s, values[i])) implies worth(w, r, s, one(answer(w.env, name@, values))) && one_string(
                one(answer(w.env, name@, values)),
            ) by {
                if has_plans(w, self.plans()) {
                    assert((self.plans().given)(ground(w)));
                    assert(flow::vendors(ground(w)));
                }
                let v = answer(w.env, name@, values);
                lemma_flat_answer(w.env, name@, values);
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                    assert(says_term(made.formal(), x));
                    let call = x->Opaque_0;
                    assert(box_says(asked, call));
                    assert forall|i: int| 0 <= i < values.len() implies argument_gives(w, #[trigger] call.args[i], s, values[i]) by {
                        assert(argument_says(asked.args@[i], call.args[i]));
                        assert(asked.args@[i] == given[i]);
                    }
                    lemma_box_gives(w, call, s, values);
                }
            }
        }
        r
    }

    /// The event a search that names no field is asked about.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                told_value(w, r, s, named_event(q)),
    )]
    fn searched_argument(&self, cols: &Columns, at: ByteSpan) -> Argument {
        proof! { lemma_event_kept(*cols); }
        let kept = if matches!(cols.event, Event::Kept) {
            self.event(cols, at)
        } else {
            None
        };
        if let Some(of) = kept {
            return Argument::Named("event".to_owned(), of);
        }
        self.all_read(cols);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies q.row == s.row by {
                lemma_seen(self.place(*cols), q, w, s);
            }
        }
        Argument::Row
    }

    /// The columns of an expression that is a box: LogScale has the answer for each name.
    #[verus_spec(r =>
        with Ghost(pattern): Ghost<Text>
        requires
            names@.len() == groups_named(pattern).len(),
            forall|i: int| 0 <= i < names@.len() ==> (#[trigger] names@[i])@ == groups_named(pattern)[i].0,
        ensures
            takes_groups(self.place(*cols), r@, boxed_groups(pattern, at)),
    )]
    pub(super) fn boxed_captures(
        &self,
        names: &[String],
        cols: &Columns,
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        proof_decl! { let ghost groups = boxed_groups(pattern, at); }
        let mut r: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                r@.len() == i,
                groups == boxed_groups(pattern, at),
                groups.len() == names@.len(),
                names@.len() == groups_named(pattern).len(),
                forall|j: int| 0 <= j < names@.len() ==> (#[trigger] names@[j])@ == groups_named(pattern)[j].0,
                forall|j: int| 0 <= j < i ==> (#[trigger] r@[j]).0@ == groups[j].0 && has_there(self.place(*cols), r@[j].1, groups[j].1),
            decreases names@.len() - i
        ))]
        while i < names.len() {
            let taken = self.boxed_capture(names[i].as_str(), cols, at);
            proof! {
                assert(names@[i as int]@ == groups_named(pattern)[i as int].0);
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                    worth(w, taken, s, groups[i as int].1(q)) && settled(groups[i as int].1(q)) && one_string(groups[i as int].1(q)) by {
                    assert(groups[i as int].1(q) == unsaid_group(q, names@[i as int]@, at));
                }
            }
            r.push((names[i].clone(), taken));
            i += 1;
        }
        r
    }

    /// What one of them takes.
    #[verus_spec(r =>
        ensures
            has_there(self.place(*cols), r, |q: Asked| unsaid_group(q, name@, at)),
    )]
    fn boxed_capture(&self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        let mut told = self.told(cols, at);
        proof_decl! { let ghost before = told@; }
        let written = Term::text(name);
        proof_decl! { let ghost text = written; }
        let named = plain_term(&self.s, written, at);
        proof_decl! { let ghost last = named; }
        told.push(Argument::Of(named));
        let mut of = Boxed::new("regex group", Why::Unsupported, told);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let made = Term::boxed(of);
        proof_decl! { let ghost boxed = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies {
                let v = unsaid_group(q, name@, at);
                worth(w, r, s, v) && settled(v) && one_string(v)
            } by {
                let args = form_args(q, at).push(Value::Str(name@));
                lemma_seen(self.place(*cols), q, w, s);
                lemma_answer_one_string(self.place(*cols), q, w, s, "regex group"@, args);
                super::place::lemma_form_args(q, at);
                lemma_text_worth(w, last, s, name@);
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, unsaid_group(q, name@, at)) by {
                    assert(says_term(boxed.formal(), x));
                    let call = x->Opaque_0;
                    assert(box_says(asked, call));
                    assert(asked.args@[0] == before[0]);
                    assert(argument_says(asked.args@[0], call.args[0]));
                    assert forall|i: int| 1 <= i < args.len() implies ((#[trigger] call.args[i]) matches means::Argument::Term(_, t)
                        && gives(w, t, s, args[i])) by {
                        assert(argument_says(asked.args@[i], call.args[i]));
                        if i < before.len() {
                            assert(asked.args@[i] == before[i]);
                        }
                    }
                    lemma_form_box_gives(w, call, s, args);
                }
            }
        }
        r
    }
}

verus! {

/// A term that is one or another by a condition has the value of the one that it picks.
proof fn lemma_either_case(
    w: World,
    r: Term,
    cases: Seq<(Predicate, Term)>,
    other: Term,
    when: Predicate,
    then: Term,
    s: Scope,
    is: bool,
    a: Value,
    b: Value,
)
    requires
        cases == seq![(when, then)],
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, last) && cases_say(
                cases,
                ps,
            ) && (last matches Some(x) && says_term(other.formal(), *x))),
        true_when(w, when, s, is),
        worth(w, then, s, a),
        worth(w, other, s, b),
    ensures
        worth(
            w,
            r,
            s,
            if is {
                a
            } else {
                b
            },
        ),
{
    let v = if is {
        a
    } else {
        b
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
        let ps = x->Choose_0;
        let last = x->Choose_1;
        assert(cases_say(cases, ps));
        assert(cases[0] == (when, then));
        assert(says(when.formal(), ps[0].0) && says_term(then.formal(), ps[0].1));
        lemma_choose_gives(
            w,
            ps,
            last,
            s,
            if is {
                0
            } else {
                1
            },
            seq![is],
            v,
        );
    }
}

} // verus!

/// What a call writes for a parameter, `left_out` where it has no such argument; none
/// for a parameter of a saved search and for what is no text.
#[verus_spec(r =>
    ensures
        r matches Some(text) ==> spelled_or(*call, name@, left_out@) == Some(text@)
            && (forall|q: Asked| #[trigger] literal_of(q, args_of(*call), name@) == (if argument(args_of(*call), name@) is Some { Some(text@) } else { None }))
            && forall|q: Asked| #[trigger] meaning::written_out(q, args_of(*call), name@),
        r is None ==> forall|q: Asked| !#[trigger] meaning::written_out(q, args_of(*call), name@),
)]
fn spelled(call: &Call, name: &str, left_out: &str) -> Option<String> {
    let Some(arg) = given(call, name) else {
        return Some(left_out.to_owned());
    };
    let given_later = match &arg.is {
        Given::Expr(expr) => matches!(expr.is, Kind::Parameter(_)),
        _ => false,
    };
    if given_later {
        return None;
    }
    let text = arg.literal()?;
    proof! {
        assert(arg_written(*arg) == Some(text@));
        assert forall|q: Asked| #[trigger] literal_of(q, args_of(*call), name@) == Some(text@) by {
            assert(literal_text(q, *arg) == Some(text@));
        }
    }
    Some(text)
}

/// What `regex()` is given: its field, its expression with the flags, and whether it
/// filters.
#[verus_verify]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(dead_code, reason = "the proof speaks of the texts it was read from")
)]
struct Searches {
    field: String,
    pattern: String,
    flags: String,
    re: Regexp,
    strict: bool,
}

verus! {

/// Whether a call of `regex()` is given these.
spec fn searches(call: Call, of: Searches) -> bool {
    &&& !call.stray
    &&& meaning::binds("regex"@, args_of(call))
    &&& reads(of.re, of.pattern@, of.flags@)
    &&& known_flags(of.flags@)
    &&& regex_groups(call) == groups_of(of.pattern@, of.flags@, |q: Asked| field(q, of.field@))
    &&& forall|q: Asked| #[trigger]
        regex_said(q, args_of(call), false) == Some(
            !of.strict || found(q, field(q, of.field@), of.pattern@, of.flags@),
        )
}

/// What `regex()` may be given.
proof fn lemma_regex_parameters()
    ensures
        meaning::is_filter("regex"@),
        meaning::is_parameter("regex"@, "field"@),
        meaning::is_parameter("regex"@, "regex"@),
        meaning::is_parameter("regex"@, "flags"@),
        meaning::is_parameter("regex"@, "strict"@),
        meaning::is_parameter("regex"@, "repeat"@),
        meaning::is_parameter("regex"@, "limit"@),
        forall|of: Text| #[trigger]
            meaning::is_parameter("regex"@, of) ==> of == "field"@ || of == "regex"@ || of
                == "flags"@ || of == "strict"@ || of == "repeat"@ || of == "limit"@,
{
    letters!["regex" "test" "in" "wildcard" "cidr" "text:contains" "text:startsWith" "text:endsWith"];
    assert("regex"@.len() == 5 && "test"@.len() == 4 && "in"@.len() == 2 && "wildcard"@.len() == 8
        && "cidr"@.len() == 4 && "text:contains"@.len() == 13 && "text:startsWith"@.len() == 15
        && "text:endsWith"@.len() == 13);
}

/// Whether `regex()` is the vendor's.
#[verifier::opaque]
spec fn regex_left(call: Call) -> bool {
    ||| call.stray
    ||| !meaning::binds("regex"@, args_of(call))
    ||| forall|q: Asked| (#[trigger] regex_said(q, args_of(call), false)) is None
}

/// It is with an argument twice.
proof fn lemma_regex_only(call: Call, names: Seq<&str>)
    requires
        names =~= seq!["field", "regex", "flags", "strict", "repeat", "limit"],
        exists|i: int| #[trigger] misfits(call.args@, names, i),
    ensures
        regex_left(call),
{
    reveal(regex_left);
    if meaning::binds("regex"@, args_of(call)) {
        lemma_regex_parameters();
        let i = choose|i: int| #[trigger] misfits(call.args@, names, i);
        lemma_misfit(call, "regex"@, names, i);
        assert(names[0]@ == "field"@ && names[1]@ == "regex"@ && names[2]@ == "flags"@);
        assert(names[3]@ == "strict"@ && names[4]@ == "repeat"@ && names[5]@ == "limit"@);
    }
}

/// It is where one of its arguments is not what its page asks for.
proof fn lemma_regex_left(call: Call)
    requires
        ({
            let args = args_of(call);
            ||| argument(args, "regex"@) is None
            ||| forall|q: Asked| !#[trigger] meaning::written_out(q, args, "regex"@)
            ||| forall|q: Asked| !#[trigger] meaning::written_out(q, args, "flags"@)
            ||| forall|q: Asked| !#[trigger] meaning::written_out(q, args, "limit"@)
            ||| forall|q: Asked| !#[trigger] meaning::written_out(q, args, "field"@)
            ||| argument(args, "field"@) is Some && forall|q: Asked|
                (#[trigger] field_of(q, args, "field"@)) is None
            ||| flag_unsaid(call, "strict"@, true)
            ||| flag_unsaid(call, "repeat"@, false)
            ||| forall|q: Asked| #[trigger] meaning::flag(q, args, "repeat"@, false) == Some(true)
        }),
    ensures
        regex_left(call),
{
    reveal(regex_left);
    reveal(flag_unsaid);
    let args = args_of(call);
    assert forall|q: Asked| (#[trigger] regex_said(q, args, false)) is None by {
        let written = meaning::written_out(q, args, "regex"@) && meaning::written_out(
            q,
            args,
            "flags"@,
        ) && meaning::written_out(q, args, "limit"@) && meaning::written_out(q, args, "field"@);
        let strict = meaning::flag(q, args, "strict"@, true);
        let repeat = meaning::flag(q, args, "repeat"@, false);
        let field = field_of(q, args, "field"@);
    }
}

/// It is where its expression is none that a module can say.
proof fn lemma_regex_unread(call: Call, pattern: Text, flags: Text)
    requires
        !meaning::captures::is_read(pattern, flags),
        spelled_or(call, "flags"@, "m"@) == Some(flags),
        argument(args_of(call), "regex"@) is Some,
        forall|q: Asked| #[trigger] literal_of(q, args_of(call), "regex"@) == Some(pattern),
        forall|q: Asked| #[trigger]
            literal_of(q, args_of(call), "flags"@) == (if argument(
                args_of(call),
                "flags"@,
            ) is Some {
                Some(flags)
            } else {
                None
            }),
    ensures
        regex_left(call),
{
    reveal(regex_left);
    let args = args_of(call);
    assert forall|q: Asked| (#[trigger] regex_said(q, args, false)) is None by {
        assert(literal_of(q, args, "regex"@) == Some(pattern));
        if argument(args, "flags"@) is Some {
            assert(literal_of(q, args, "flags"@) == Some(flags));
        }
    }
}

} // verus!
/// Reads what the call is given. With `repeat=true` "multiple matches yields multiple
/// events", which is no filter, so such a call is left out.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> searches(*call, of),
        r is None ==> regex_left(*call),
)]
fn regex_given(call: &Call) -> Option<Searches> {
    let parameters = ["field", "regex", "flags", "strict", "repeat", "limit"];
    if !call.only(&parameters) {
        proof! {
            if call.stray {
                reveal(regex_left);
            } else {
                lemma_regex_only(*call, parameters@);
            }
        }
        return None;
    }
    let outcome = given(call, "regex");
    proof! {
        if outcome is None {
            lemma_regex_left(*call);
        }
    }
    outcome?;
    let (Some(pattern), Some(flags)) = (spelled(call, "regex", ""), spelled(call, "flags", "m"))
    else {
        proof! { lemma_regex_left(*call); }
        return None;
    };
    // The limit changes nothing that is lowered, but a query in it would be read by
    // nobody.
    let (Some(_), Some(name)) = (spelled(call, "limit", ""), spelled(call, "field", RAW)) else {
        proof! { lemma_regex_left(*call); }
        return None;
    };
    if is_ticked(&name) {
        proof! {
            reveal_strlit("@rawstring");
            assert(argument(args_of(*call), "field"@) is Some);
            assert forall|q: Asked| (#[trigger] field_of(q, args_of(*call), "field"@)) is None by {
                assert(literal_of(q, args_of(*call), "field"@) == Some(name@));
                assert(meaning::written_out(q, args_of(*call), "field"@));
            }
            lemma_regex_left(*call);
        }
        return None;
    }
    let outcome = turned_on(call, "strict", true);
    proof! {
        if outcome is None {
            lemma_regex_left(*call);
        }
    }
    let strict = outcome?;
    let Some(false) = turned_on(call, "repeat", false) else {
        proof! { lemma_regex_left(*call); }
        return None;
    };
    let outcome = regexp(&pattern, &flags);
    proof! {
        if outcome is None {
            lemma_regex_unread(*call, pattern@, flags@);
        }
    }
    let re = outcome?;
    proof! {
        lemma_regex_parameters();
        lemma_binds(*call, "regex"@, parameters@);
    }
    let r = Searches {
        field: name,
        pattern,
        flags,
        re,
        strict,
    };
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        assert forall|q: Asked| #[trigger] regex_said(q, args_of(*call), false) == Some(
            !r.strict || found(q, field(q, r.field@), r.pattern@, r.flags@),
        ) by {
            let args = args_of(*call);
            assert(literal_of(q, args, "regex"@) == Some(r.pattern@));
            assert(meaning::flag(q, args, "strict"@, true) == Some(r.strict));
            assert(meaning::flag(q, args, "repeat"@, false) == Some(false));
            assert(meaning::written_out(q, args, "regex"@) && meaning::written_out(q, args, "flags"@));
            assert(meaning::written_out(q, args, "limit"@) && meaning::written_out(q, args, "field"@));
            if argument(args, "flags"@) is Some {
                assert(literal_of(q, args, "flags"@) == Some(r.flags@));
            }
            if argument(args, "field"@) is Some {
                assert(literal_of(q, args, "field"@) == Some(r.field@));
                assert(field_of(q, args, "field"@) == Some(r.field@));
            }
        }
    }
    Some(r)
}

#[verus_verify]
impl Lowerer<'_> {
    /// `regex()`: a filter, unless `strict=false`, and a column for each named group.
    #[verus_spec(r =>
        ensures
            r matches Some(c) ==> !call.stray && meaning::binds("regex"@, args_of(*call))
                && passes_as(self.place(*cols), c.test, |q: Asked| regex_said(q, args_of(*call), false))
                && takes_groups(self.place(*cols), c.extracts@, regex_groups(*call)),
            r is None ==> leaves(self.place(*cols), *call, "regex"@, |q: Asked| regex_said(q, args_of(*call), false)),
    )]
    pub(super) fn regex(&self, call: &Call, cols: &Columns) -> Option<Cond> {
        let outcome = regex_given(call);
        proof! {
            if outcome is None {
                reveal(regex_left);
            }
        }
        let of = outcome?;
        let read = self.read(&of.field, cols, call.at).0;
        proof_decl! { let ghost first = read; }
        let test = if of.strict {
            self.regex_test(read, &of.re, false)
        } else {
            literal(&self.s, true, call.at)
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                true_when(w, test, s, regex_said(q, args_of(*call), false)->0) by {
                lemma_seen(self.place(*cols), q, w, s);
                lemma_field_seen(self.place(*cols), q, w, s, of.field@);
                assert(worth(w, first, s, field(q, of.field@)));
            }
        }
        let again = self.read(&of.field, cols, call.at).0;
        proof_decl! { let ghost says = |q: Asked| field(q, of.field@); }
        proof_with! { Ghost(self.place(*cols)), Ghost(says), Ghost(of.pattern@), Ghost(of.flags@) }
        let extracts = self.captures(&again, &of.re, call.at);
        Some(Cond { test, extracts })
    }
}
