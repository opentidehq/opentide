//! What `kvParse()` gives for one key of a text.
//!
//! What is proved, with the defaults (`separatorPadding=unknown`, `onDuplicate=keepLast`,
//! no `excludeEmpty`): where a text is one whose pairs `meaning` reads, the term has the
//! value of the key's last pair, and none where the key has no pair. Where `meaning`
//! reads no pairs, nothing is claimed here.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, numbered_group};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means};
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Found, State, Tree, fresh, matches_from, outcomes};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match, match_of, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::captures::{lemma_asked, lemma_group_comes, lemma_group_read};
use super::compared::text_test;
#[cfg(verus_keep_ghost)]
use super::compared::{as_texts, lemma_any_passes};
#[cfg(verus_keep_ghost)]
use super::flow::kv_found::{a_key, holds_value};
#[cfg(verus_keep_ghost)]
use super::flow::kv_holds;
#[cfg(verus_keep_ghost)]
use super::flow::kv_named::last_of;
#[cfg(verus_keep_ghost)]
use super::flow::kv_reads::jv;
#[cfg(verus_keep_ghost)]
use super::flow::kv_text as said;
use super::kv_build::Pairs;
#[cfg(verus_keep_ghost)]
use super::kv_build::defaults;
#[cfg(verus_keep_ghost)]
use super::meaning::open_name;
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::parsed::{kv_plain, kv_read};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_called;
use crate::form::Argument;
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, put_in, says, says_function, says_term, terms_say};
use crate::placed::{put, term};
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_is_coalesce;
#[cfg(verus_keep_ghost)]
use crate::told::lemma_constant_worth;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_plans;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_present_tells, lemma_text_worth, tells, there, true_when, worth};
use crate::words::{Case, Dialect, Span, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;

verus! {

/// A text or nothing, as a value.
pub(super) open spec fn held(of: Option<Text>) -> Value {
    match of {
        Some(t) => Value::Str(t),
        None => Value::Missing,
    }
}

/// What a group of the first match of an expression takes from a text.
spec fn group_value(pattern: Text, t: Text, group: nat) -> Value {
    match regex_matches(
        opentide_semantics::words::Dialect::Java,
        pattern,
        Seq::empty(),
        opentide_semantics::words::Case::Exact,
        Asks::First,
        t,
    ) {
        Some(of) => if of.len() > 0 {
            held(numbered_group(of[0], group))
        } else {
            Value::Missing
        },
        None => Value::Missing,
    }
}

/// Whether a part of a text matches an expression.
pub(super) open spec fn hits(pattern: Text, t: Text) -> bool {
    regex_matches(
        opentide_semantics::words::Dialect::Java,
        pattern,
        Seq::empty(),
        opentide_semantics::words::Case::Exact,
        Asks::Part,
        t,
    ) matches Some(of) && of.len() > 0
}

/// What a key of a text that is not of the forms that leave no doubt has: LogScale's
/// answer for that text and that key.
pub(super) closed spec fn said_form(e: Env, key: Text, t: Text) -> Value {
    one(
        answer(
            e,
            "kvParse() value"@,
            seq![
                Value::Str(t),
                Value::Str(key),
                Value::Bool(false),
                Value::Bool(false),
                Value::Bool(true),
            ],
        ),
    )
}

/// What the term for a key is worth, with the defaults: nothing without a text, what
/// the expression takes where the text is of the forms that leave no doubt, and
/// [`said_form`] otherwise.
pub(super) closed spec fn kv_term(e: Env, key: Text, of: Option<Text>) -> Value {
    match of {
        None => Value::Missing,
        Some(t) => if hits(kv_holds::pattern(), t) {
            let pattern = said::pattern(key);
            first_of_three(
                group_value(pattern, t, 1),
                group_value(pattern, t, 2),
                group_value(pattern, t, 3),
            )
        } else {
            said_form(e, key, t)
        },
    }
}

/// Where `meaning` reads the pairs of a text, the term has the value of the key's last.
pub(super) proof fn lemma_kv_term(e: Env, key: Text, t: Text, ps: Seq<(Text, Text)>)
    requires
        a_key(key),
        kv_plain(t),
        kv_read(t, '=') == Some(ps),
    ensures
        kv_term(e, key, Some(t)) == held(last_of(ps, key)),
{
    lemma_plain(t);
    lemma_groups(key, t, ps);
}

/// Without a text there is no value.
pub(super) proof fn lemma_kv_term_none(e: Env, key: Text)
    ensures
        kv_term(e, key, None) == Value::Missing,
{
}

/// It is a value that a field holds, where the answers of the run are.
pub(super) proof fn lemma_kv_term_one(e: Env, key: Text, of: Option<Text>)
    requires
        super::seen::vendors(e),
    ensures
        one_string(kv_term(e, key, of)),
{
    if let Some(t) = of {
        let values = seq![
            Value::Str(t),
            Value::Str(key),
            Value::Bool(false),
            Value::Bool(false),
            Value::Bool(true),
        ];
        assert(one_string(answer(e, "kvParse() value"@, values)));
    }
}

/// Whether a term is what a group takes, wherever its text is the value.
spec fn takes(r: Term, of: Term, pattern: Text, group: nat) -> bool {
    forall|w: World, s: Scope, t: Text| #[trigger]
        worth(w, of, s, Value::Str(t)) ==> worth(w, r, s, group_value(pattern, t, group))
}

/// The first of three values that is one.
spec fn first_of_three(a: Value, b: Value, c: Value) -> Value {
    if !(a is Missing) {
        a
    } else if !(b is Missing) {
        b
    } else {
        c
    }
}

/// No match starts behind the start of a text, and none at it where there is no
/// outcome there.
proof fn lemma_none(name: Text, t: Text, at: nat)
    requires
        outcomes(said::tree(name), t, fresh(0, 3)).len() == 0,
    ensures
        matches_from(jv(), said::tree(name), t, 3, at, None).len() == 0,
    decreases t.len() + 1 - at,
{
    let tree = said::tree(name);
    if at <= t.len() {
        if at > 0 {
            reveal_with_fuel(outcomes, 2);
            reveal(opentide_semantics::pattern::is_place);
            let first = Tree::At(opentide_semantics::pattern::Place::Start);
            assert(outcomes(first, t, fresh(at, 3)) =~= Seq::<State>::empty());
            assert(outcomes(tree, t, fresh(at, 3)) =~= Seq::<State>::empty());
        }
        lemma_none(name, t, at + 1);
    }
}

/// The three groups of the expression, of which the first that holds something has
/// the value of the key's last pair.
proof fn lemma_groups(name: Text, t: Text, pairs: Seq<(Text, Text)>)
    requires
        kv_plain(t),
        a_key(name),
        kv_read(t, '=') == Some(pairs),
    ensures
        first_of_three(
            group_value(said::pattern(name), t, 1),
            group_value(said::pattern(name), t, 2),
            group_value(said::pattern(name), t, 3),
        ) == held(last_of(pairs, name)),
{
    hide(said::pattern);
    said::lemma_finds(name, t, pairs);
    said::lemma_reads(name);
    let java = opentide_semantics::words::Dialect::Java;
    let exact = opentide_semantics::words::Case::Exact;
    let p = opentide_semantics::perl::read_perl(
        jv(),
        said::pattern(name),
        said::given_flags(),
        true,
    )->0;
    assert(p.tree == said::tree(name) && p.groups == 3);
    let flags = Seq::<char>::empty();
    assert(!flags.contains('s') && !flags.contains('m') && !flags.contains('x'));
    let found = matches_from(jv(), p.tree, t, 3, 0, None);
    assert(regex_matches(java, said::pattern(name), flags, exact, Asks::First, t) == Some(
        found.map_values(|f: Found| match_of(t, f, p.names)),
    )) by {
        reveal(regex_matches);
        reveal(opentide_semantics::text::read_pattern);
    }
    let outs = outcomes(p.tree, t, fresh(0, 3));
    match last_of(pairs, name) {
        Some(v) => {
            let x = outs[0];
            assert(opentide_semantics::pattern::first_of(
                outs,
                opentide_semantics::pattern::Want::Any,
            ) == Some(x));
            assert(found.len() > 0 && found[0] == (Found { start: 0, end: x }));
            let m = match_of(t, found[0], p.names);
            let from = fresh(0, 3);
            let (group, a, b) = choose|group: int, a: nat, b: nat|
                {
                    &&& 0 <= group < 3
                    &&& a <= b <= t.len()
                    &&& t.subrange(a as int, b as int) == v
                    &&& (#[trigger] from.groups.update(group, Some((a, b)))) == x.groups
                };
            assert(x.groups.len() == 3);
            assert(m.groups.len() == 4);
            assert(x.groups[0] == if group == 0 {
                Some((a, b))
            } else {
                None
            });
            assert(x.groups[1] == if group == 1 {
                Some((a, b))
            } else {
                None
            });
            assert(x.groups[2] == if group == 2 {
                Some((a, b))
            } else {
                None
            });
            assert(numbered_group(m, 1) == if group == 0 {
                Some(v)
            } else {
                None
            });
            assert(numbered_group(m, 2) == if group == 1 {
                Some(v)
            } else {
                None
            });
            assert(numbered_group(m, 3) == if group == 2 {
                Some(v)
            } else {
                None
            });
        },
        None => {
            lemma_none(name, t, 0);
        },
    }
}

/// The test of a whole text holds of one whose pairs are read.
proof fn lemma_plain(t: Text)
    requires
        kv_plain(t),
        kv_read(t, '=') is Some,
    ensures
        regex_matches(
            opentide_semantics::words::Dialect::Java,
            kv_holds::pattern(),
            Seq::empty(),
            opentide_semantics::words::Case::Exact,
            Asks::Part,
            t,
        ) matches Some(of) && of.len() > 0,
{
    hide(kv_holds::pattern);
    kv_holds::lemma_holds(false);
    let flags = Seq::<char>::empty();
    assert(!flags.contains('s') && !flags.contains('m') && !flags.contains('x'));
    let p = opentide_semantics::perl::read_perl(
        jv(),
        kv_holds::pattern(),
        said::given_flags(),
        false,
    )->0;
    let start = fresh(0, p.groups);
    let outs = outcomes(p.tree, t, start);
    assert(outs.len() > 0);
    assert(opentide_semantics::pattern::first_of(outs, opentide_semantics::pattern::Want::Any)
        == Some(outs[0]));
    let found = matches_from(jv(), p.tree, t, p.groups, 0, None);
    assert(found.len() > 0);
    reveal(regex_matches);
    reveal(opentide_semantics::text::read_pattern);
}

/// `coalesce` of three values is the first of them that is one.
proof fn lemma_three(w: World, r: Term, of: Seq<Term>, at: Scope, a: Value, b: Value, c: Value)
    requires
        of.len() == 3,
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(of),
                xs,
            ) && says_function(call_json("coalesce"@, each(of)), f)),
        worth(w, of[0], at, a),
        worth(w, of[1], at, b),
        worth(w, of[2], at, c),
    ensures
        worth(w, r, at, first_of_three(a, b, c)),
{
    let values = seq![a, b, c];
    let v = first_of_three(a, b, c);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        if let means::Term::Call(f, xs, _) = x {
            lemma_is_coalesce(each(of), f);
            lemma_first_given(w.env, values);
            assert forall|i: int| 0 <= i < of.len() implies worth(
                w,
                #[trigger] of[i],
                at,
                values[i],
            ) by {}
            crate::called::lemma_arguments_give(w, of, xs, at, values);
            crate::called::lemma_call_gives(w, f, xs, at, values, v);
        }
    }
}

/// What `coalesce` gives for three values.
proof fn lemma_first_given(e: opentide_semantics::env::Env, args: Seq<Value>)
    requires
        args.len() == 3,
    ensures
        forall|inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>| #[trigger]
            call(
                e,
                means::Function::Coalesce { empty: means::Choice::Set(false) },
                args,
                false,
                inner,
            ) == Ok::<Value, opentide_semantics::env::Stop>(
                first_of_three(args[0], args[1], args[2]),
            ),
{
    reveal(call);
    reveal_with_fuel(Seq::filter, 4);
    assert(!opentide_semantics::env::taken(e, means::Choice::Set(false)));
    assert(args.drop_last() =~= seq![args[0], args[1]]);
    assert(args.drop_last().drop_last() =~= seq![args[0]]);
    assert(args.drop_last().drop_last().drop_last() =~= Seq::empty());
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// Whether a part of a text matches an expression.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, t: Text|
                #![trigger worth(w, value, s, Value::Str(t))]
                worth(w, value, s, Value::Str(t)) ==> true_when(w, r, s, hits(pattern@, t)),
            forall|w: World, s: Scope|
                #[trigger] worth(w, value, s, Value::Missing) ==> true_when(w, r, s, false),
    )]
    pub(super) fn found(&self, value: Term, pattern: &str, at: ByteSpan) -> Predicate {
        let written = term(&self.s, Term::text(pattern), at);
        let op = Op::Regex(Choice::of(Case::Exact), Dialect::Java, "", Span::Part);
        let values = vec![written];
        proof_decl! { let ghost (of, all, tested) = (op, values@, value); }
        let test = text_test(value, op, values, Truth::False);
        let r = put(&self.s, test, at);
        proof! {
            reveal_strlit("");
            assert forall|w: World, s: Scope, t: Text|
                #![trigger worth(w, tested, s, Value::Str(t))]
                worth(w, tested, s, Value::Str(t)) implies true_when(w, r, s, hits(pattern@, t)) by {
                lemma_text_worth(w, written, s, pattern@);
                let v = Value::Str(t);
                let u = Value::Str(pattern@);
                let given = seq![u];
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    s,
                    hits(pattern@, t),
                ) by {
                    let test = p->Test_0;
                    Case::Exact.lemma_reads();
                    Dialect::Java.lemma_reads();
                    Span::Part.lemma_reads();
                    assert(crate::made::op_says(of, test.op));
                    assert(crate::made::case_says(of, test.case));
                    assert forall|i: int| 0 <= i < all.len() implies worth(
                        w,
                        #[trigger] all[i],
                        s,
                        given[i],
                    ) by {}
                    crate::tested::lemma_made_so_tells(
                        w,
                        p,
                        tested,
                        of,
                        all,
                        as_texts(false, Truth::False),
                        s,
                        v,
                        given,
                    );
                    let case = opentide_semantics::env::taken(w.env, test.case);
                    lemma_any_passes(w.env, w.module.tokenizers, test.op, case, v, pattern@);
                    opentide_semantics::value::lemma_one_is_settled(v);
                    let listed = opentide_semantics::value::listed(opentide_semantics::value::one(v));
                    assert(listed =~= seq![v]);
                    assert(super::patterns::flags_of(test.op) =~= Seq::<char>::empty());
                    super::patterns::lemma_regex_compare(
                        w.env,
                        w.module.tokenizers,
                        test.op,
                        case,
                        listed[0],
                        pattern@,
                    );
                }
            }
            assert forall|w: World, s: Scope| #[trigger]
                worth(w, tested, s, Value::Missing) implies true_when(w, r, s, false) by {
                lemma_text_worth(w, written, s, pattern@);
                let given = seq![Value::Str(pattern@)];
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                    w,
                    p,
                    s,
                    false,
                ) by {
                    assert forall|i: int| 0 <= i < all.len() implies worth(
                        w,
                        #[trigger] all[i],
                        s,
                        given[i],
                    ) by {}
                    crate::tested::lemma_made_so_tells(
                        w,
                        p,
                        tested,
                        of,
                        all,
                        as_texts(false, Truth::False),
                        s,
                        Value::Missing,
                        given,
                    );
                }
            }
        }
        r
    }

    /// What a group of an expression takes from a text, its first match.
    #[verus_spec(r =>
        ensures
            takes(r, *text, pattern@, group as nat),
    )]
    fn kv_group(&self, text: &Term, pattern: &str, group: u32, at: ByteSpan) -> Term {
        let args = vec![text.again()];
        proof_decl! { let ghost (from, given) = (args@[0], args@); }
        let first = Term::call("capture", args);
        proof_decl! { let ghost a = first.formal(); }
        let second = first.with("pattern", pattern);
        proof_decl! { let ghost b = second.formal(); }
        let third = second.with("dialect", Dialect::Java);
        proof_decl! { let ghost c = third.formal(); }
        let fourth = third.with("group", group);
        proof_decl! { let ghost d = fourth.formal(); }
        let exact = Choice::of(Case::Exact);
        proof_decl! { let ghost letters = exact; }
        let fifth = fourth.with("case", exact);
        proof_decl! { let ghost e = fifth.formal(); }
        let r = term(&self.s, fifth, at);
        proof! {
            assert(given =~= seq![from]);
            lemma_capture(*text, from, seq![a, b, c, d, e, e], r, pattern@, group, letters);
        }
        r
    }

    /// What `kvParse()` gives for one key of a text, open where the text is
    /// not of the forms that leave no doubt.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            pairs.groups == 3 || pairs.groups == 4,
        ensures
            !first && !no_empty && defaults(*pairs) && a_key(key@) ==> forall|
                w: World,
                s: Scope,
                t: Text,
                ps: Seq<(Text, Text)>,
            |
                #![trigger worth(w, *text, s, Value::Str(t)), last_of(ps, key@)]
                worth(w, *text, s, Value::Str(t)) && kv_plain(t) && kv_read(t, '=') == Some(ps)
                    ==> worth(w, r, s, held(last_of(ps, key@))),
            !first && !no_empty && defaults(*pairs) && a_key(key@) ==> forall|
                w: World,
                s: Scope,
                of: Option<Text>,
            | has_plans(w, self.plans()) && #[trigger] worth(w, *text, s, held(of))
                ==> worth(w, r, s, kv_term(w.env, key@, of)),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(super) fn kv_value(
        &self,
        text: &Term,
        key: &str,
        first: bool,
        no_empty: bool,
        pairs: &Pairs,
        at: ByteSpan,
    ) -> Term {
        let pattern = pairs.pattern(key, first);
        let mut groups: Vec<Term> = Vec::new();
        let mut group = 1_u32;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= group <= pairs.groups + 1,
                pairs.groups <= 4,
                groups@.len() == group - 1,
                forall|i: int| 0 <= i < groups@.len() ==> takes(#[trigger] groups@[i], *text, pattern@, (i + 1) as nat),
            decreases pairs.groups + 1 - group
        ))]
        while group <= pairs.groups {
            let taken = self.kv_group(text, &pattern, group, at);
            groups.push(taken);
            group += 1;
        }
        proof_decl! { let ghost all = groups@; }
        let mut parsed = Term::call("coalesce", groups);
        proof_decl! { let ghost coalesced = parsed; }
        if no_empty {
            parsed = parsed.with("empty", true);
        }
        let searched = text.again();
        proof_decl! { let ghost tested = searched; }
        let plain = self.found(searched, &pairs.text, at);
        let present = Predicate::present(text.again());
        let other = put(&self.s, present, at);
        let one_key = term(&self.s, Term::text(key), at);
        // The options change which pair a key has, so each is told.
        let without = Term::constant(Constant::Bool(no_empty));
        proof_decl! { let ghost bare_without = without; }
        let without = term(&self.s, without, at);
        let earliest = Term::constant(Constant::Bool(first));
        proof_decl! { let ghost bare_earliest = earliest; }
        let earliest = term(&self.s, earliest, at);
        let padded = Term::constant(Constant::Bool(pairs.spaced));
        proof_decl! { let ghost bare_padded = padded; }
        let padded = term(&self.s, padded, at);
        proof_decl! { let ghost (w_, e_, p_) = (without, earliest, padded); }
        let asked = vec![
            Argument::Named("text".to_owned(), text.again()),
            Argument::Named("key".to_owned(), one_key),
            Argument::Named("excludeEmpty".to_owned(), without),
            Argument::Named("keepFirst".to_owned(), earliest),
            Argument::Named("separatorPadding".to_owned(), padded),
        ];
        proof_decl! { let ghost (key_term, args_given) = (one_key, asked@); }
        let unsaid = self.asked_box("kvParse() value", asked, at);
        let value = term(&self.s, parsed, at);
        let cases = vec![(plain, value), (other, unsaid)];
        proof_decl! { let ghost given = cases@; }
        let made = Term::choose(cases, None);
        let r = term(&self.s, made, at);
        proof! {
            if !first && !no_empty && defaults(*pairs) && a_key(key@) {
                assert forall|w: World, s: Scope, t: Text, ps: Seq<(Text, Text)>|
                    #![trigger worth(w, *text, s, Value::Str(t)), last_of(ps, key@)]
                    worth(w, *text, s, Value::Str(t)) && kv_plain(t) && kv_read(t, '=') == Some(ps)
                        implies worth(w, r, s, held(last_of(ps, key@))) by {
                    let v = held(last_of(ps, key@));
                    assert(all.len() == 3);
                    assert(takes(all[0], *text, pattern@, 1));
                    assert(takes(all[1], *text, pattern@, 2));
                    assert(takes(all[2], *text, pattern@, 3));
                    lemma_groups(key@, t, ps);
                    lemma_three(
                        w,
                        coalesced,
                        all,
                        s,
                        group_value(pattern@, t, 1),
                        group_value(pattern@, t, 2),
                        group_value(pattern@, t, 3),
                    );
                    assert(worth(w, value, s, v));
                    lemma_plain(t);
                    assert(worth(w, tested, s, Value::Str(t)));
                    assert(true_when(w, plain, s, true));
                    lemma_chosen(w, r, made, given, *text, s, t, v);
                }
                assert forall|w: World, s: Scope, of: Option<Text>| has_plans(w, self.plans()) && #[trigger]
                    worth(w, *text, s, held(of)) implies worth(w, r, s, kv_term(w.env, key@, of)) by {
                    assert(all.len() == 3);
                    assert(takes(all[0], *text, pattern@, 1));
                    assert(takes(all[1], *text, pattern@, 2));
                    assert(takes(all[2], *text, pattern@, 3));
                    match of {
                        Some(t) => {
                            let hit = hits(kv_holds::pattern(), t);
                            assert(worth(w, tested, s, Value::Str(t)));
                            assert(true_when(w, plain, s, hit));
                            if hit {
                                lemma_three(
                                    w,
                                    coalesced,
                                    all,
                                    s,
                                    group_value(pattern@, t, 1),
                                    group_value(pattern@, t, 2),
                                    group_value(pattern@, t, 3),
                                );
                                assert(worth(w, value, s, kv_term(w.env, key@, of)));
                                lemma_chosen(w, r, made, given, *text, s, t, kv_term(w.env, key@, of));
                            } else {
                                let values = seq![
                                    Value::Str(t),
                                    Value::Str(key@),
                                    Value::Bool(false),
                                    Value::Bool(false),
                                    Value::Bool(true),
                                ];
                                lemma_text_worth(w, key_term, s, key@);
                                lemma_constant_worth(w, Constant::Bool(no_empty), bare_without, s);
                                lemma_constant_worth(w, Constant::Bool(first), bare_earliest, s);
                                lemma_constant_worth(w, Constant::Bool(pairs.spaced), bare_padded, s);
                                assert(worth(w, w_, s, values[2]));
                                assert(worth(w, e_, s, values[3]));
                                assert(worth(w, p_, s, values[4]));
                                assert forall|i: int| #![trigger args_given[i]] 0 <= i < args_given.len() implies (args_given[i] matches Argument::Named(_, x) && worth(w, x, s, values[i])) by {}
                                assert(worth(w, unsaid, s, one(answer(w.env, "kvParse() value"@, values))));
                                lemma_unread(w, r, made, given, *text, s, t, kv_term(w.env, key@, of));
                            }
                        },
                        None => {
                            assert(worth(w, tested, s, Value::Missing));
                            assert(true_when(w, plain, s, false));
                            lemma_without(w, r, made, given, *text, s);
                        },
                    }
                }
            }
        }
        r
    }
}

verus! {

/// A call of `capture` as it is built is worth what its group takes.
proof fn lemma_capture(
    text: Term,
    from: Term,
    parts: Seq<formal::Json>,
    r: Term,
    pattern: Text,
    group: u32,
    letters: Choice<Case>,
)
    requires
        letters.formal() == Case::Exact.formal(),
        from.formal() == text.formal(),
        parts.len() == 6,
        parts[0] == call_json("capture"@, each(seq![from])),
        put_in(parts[0], "pattern"@, formal::Json::Str(pattern), parts[1]),
        put_in(parts[1], "dialect"@, Dialect::Java.formal(), parts[2]),
        put_in(parts[2], "group"@, group.formal(), parts[3]),
        put_in(parts[3], "case"@, letters.formal(), parts[4]),
        parts[5] == parts[4],
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(parts[5], x),
    ensures
        takes(r, text, pattern, group as nat),
{
    let flags = Seq::<char>::empty();
    let args = seq![from];
    lemma_asked(parts, each(args), pattern, letters, flags, group);
    assert forall|w: World, s: Scope, t: Text| #[trigger]
        worth(w, text, s, Value::Str(t)) implies worth(
        w,
        r,
        s,
        group_value(pattern, t, group as nat),
    ) by {
        let v = Value::Str(t);
        let to = group_value(pattern, t, group as nat);
        assert(worth(w, from, s, v));
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            s,
            to,
        ) by {
            assert(says_term(parts[5], x));
            let deep = lemma_called(parts[5], "capture"@, each(args), x);
            let f = x->Call_0;
            lemma_group_read(parts[5], each(args), pattern, letters, flags, group as nat, deep, f);
            Case::Exact.lemma_reads();
            assert(f->Capture_case == means::Choice::Set(opentide_semantics::words::Case::Exact));
            opentide_semantics::value::lemma_one_is_settled(v);
            assert(opentide_semantics::json::as_text(v) == Some(t));
            lemma_group_comes(w.env, f, group as nat, v, to);
            assert forall|i: int| 0 <= i < args.len() implies worth(
                w,
                #[trigger] args[i],
                s,
                seq![v][i],
            ) by {}
            crate::called::lemma_arguments_give(w, args, x->Call_1, s, seq![v]);
            crate::called::lemma_call_gives(w, f, x->Call_1, s, seq![v], to);
        }
    }
}

/// The first case of a `choose` that holds gives its value.
proof fn lemma_chosen(
    w: World,
    r: Term,
    made: Term,
    cases: Seq<(Predicate, Term)>,
    text: Term,
    at: Scope,
    t: Text,
    v: Value,
)
    requires
        cases.len() == 2,
        true_when(w, cases[0].0, at, true),
        worth(w, cases[0].1, at, v),
        worth(w, text, at, Value::Str(t)),
        forall|p: means::Predicate| #[trigger]
            says(cases[1].0.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(text.formal(), x) && empty == means::Choice::Set(false)),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && crate::made::cases_say(cases, ps) && other is None),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(made.formal(), x),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        assert(says_term(made.formal(), x));
        let ps = x->Choose_0;
        assert(says(cases[0].0.formal(), ps[0].0) && says_term(cases[0].1.formal(), ps[0].1));
        assert(says(cases[1].0.formal(), ps[1].0));
        let here = ps[1].0->Present_0;
        lemma_present_tells(w, here, at, Value::Str(t));
        let holds = seq![true, true];
        assert forall|i: int| 0 <= i < ps.len() implies tells(
            w,
            #[trigger] ps[i].0,
            at,
            holds[i],
        ) by {
            assert(i == 0 || i == 1);
        }
        lemma_choose_gives(w, ps, None, at, 0, holds, v);
    }
}

/// Where the text is not of those forms, the term has the value of the second case.
proof fn lemma_unread(
    w: World,
    r: Term,
    made: Term,
    cases: Seq<(Predicate, Term)>,
    text: Term,
    at: Scope,
    t: Text,
    v: Value,
)
    requires
        cases.len() == 2,
        true_when(w, cases[0].0, at, false),
        worth(w, cases[1].1, at, v),
        worth(w, text, at, Value::Str(t)),
        forall|p: means::Predicate| #[trigger]
            says(cases[1].0.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(text.formal(), x) && empty == means::Choice::Set(false)),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && crate::made::cases_say(cases, ps) && other is None),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(made.formal(), x),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        assert(says_term(made.formal(), x));
        let ps = x->Choose_0;
        assert(says(cases[0].0.formal(), ps[0].0));
        assert(says_term(cases[1].1.formal(), ps[1].1));
        assert(says(cases[1].0.formal(), ps[1].0));
        let here = ps[1].0->Present_0;
        lemma_present_tells(w, here, at, Value::Str(t));
        let holds = seq![false, true];
        assert forall|i: int| 0 <= i < ps.len() implies tells(
            w,
            #[trigger] ps[i].0,
            at,
            holds[i],
        ) by {
            assert(i == 0 || i == 1);
        }
        lemma_choose_gives(w, ps, None, at, 1, holds, v);
    }
}

/// Without a text, no case is so.
proof fn lemma_without(
    w: World,
    r: Term,
    made: Term,
    cases: Seq<(Predicate, Term)>,
    text: Term,
    at: Scope,
)
    requires
        cases.len() == 2,
        true_when(w, cases[0].0, at, false),
        worth(w, text, at, Value::Missing),
        forall|p: means::Predicate| #[trigger]
            says(cases[1].0.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(text.formal(), x) && empty == means::Choice::Set(false)),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && crate::made::cases_say(cases, ps) && other is None),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(made.formal(), x),
    ensures
        worth(w, r, at, Value::Missing),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Missing,
    ) by {
        assert(says_term(made.formal(), x));
        let ps = x->Choose_0;
        assert(says(cases[0].0.formal(), ps[0].0));
        assert(says(cases[1].0.formal(), ps[1].0));
        let here = ps[1].0->Present_0;
        lemma_present_tells(w, here, at, Value::Missing);
        let holds = seq![false, false];
        assert forall|i: int| 0 <= i < ps.len() implies tells(
            w,
            #[trigger] ps[i].0,
            at,
            holds[i],
        ) by {
            assert(i == 0 || i == 1);
        }
        lemma_choose_gives(w, ps, None, at, 2, holds, Value::Missing);
    }
}

} // verus!
