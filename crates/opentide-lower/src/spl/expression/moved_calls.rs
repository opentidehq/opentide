//! `now()`, `relative_time` and `strptime`.
use super::called::is_there;
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller};
#[cfg(verus_keep_ghost)]
use super::listed_said::lemma_values;
#[cfg(verus_keep_ghost)]
use super::moved_said::{
    is_a_time, is_moved, is_now, is_parsed, lemma_modified, lemma_moved_said, lemma_now_made,
    lemma_now_said, lemma_parsed_said, moved_to, moves_alike, reads_same,
};
#[cfg(verus_keep_ghost)]
use super::said::{args_give, lemma_one_more_arg};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, side};
use super::sums::Check;
use super::timed_calls::as_time;
#[cfg(verus_keep_ghost)]
use super::timed_said::{
    all_single, is_single, lemma_all_single, reads_alike, time_held, time_read,
};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, cut_free, lemma_cut_free_chain, lemma_uncovered, made_said, told_made, told_val,
    value_said,
};
use super::{Types, Val, any_value, told_text};
use crate::cast::moment;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Duration, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, put_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::On;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::gone;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::times::{instant, modified, snaps};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::terms::{relative, to_second};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::written_text;
use crate::spl::plain::{Expr, Says};
use crate::spl::table::{Kind, Table};
use crate::spl::time::{Step, characters, step};
#[cfg(verus_keep_ghost)]
use crate::spl::times::{
    after_part, asked as asks_time, first_part, held, lemma_bin_worth, lemma_now_worth,
    lemma_step_shape, lemma_unmarked,
};
use crate::spl::{Lowering, settled};
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
use crate::worked::only_where;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fits, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

/// The names of units, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// No name of more than one letter that snaps ends in an `s`.
proof fn lemma_no_plural(name: Text)
    requires
        name.len() > 1,
        name.last() == 's' || name.last() == 'S',
    ensures
        !snaps(name),
{
    letters!["s" "sec" "second" "m" "min" "minute" "h" "hr" "hour" "d" "day" "mon" "month" "y" "yr" "year"];
    let small = fold(Case::Ascii, name);
    assert(small.len() == name.len());
    assert(small[small.len() - 1] == ascii_lower(name.last()));
    assert(small[small.len() - 1] == 's');
}

} // verus!

/// Whether a modifier snaps to the plural of a unit (`@days`), of which `relative_time` gives
/// nothing and a word of the window the start of one.
#[verus_spec(r => ensures r ==> !reads_same(modifier@))]
fn snaps_to_plural(modifier: &str) -> bool {
    let of = characters(modifier);
    let mut next = 0;
    proof! { assert(of@.skip(0) =~= modifier@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= of@.len(),
            of@ == modifier@,
            reads_same(modifier@) ==> reads_same(of@.skip(next as int)),
        decreases of@.len() - next,
    ))]
    while next < of.len() {
        proof_decl! { let ghost rest = of@.skip(next as int); }
        proof! {
            assert(rest[0] == of@[next as int]);
            assert(of@.subrange(next as int, of@.len() as int) =~= rest);
        }
        let Some((part, after)) = step(&of, next, of.len()) else {
            return false;
        };
        proof! {
            lemma_step_shape(rest, part);
            assert(of@.subrange(after as int, of@.len() as int) =~= of@.skip(after as int));
        }
        if matches!(part, Step::Snap(_)) && after - next > 2 {
            let last = of[after - 1];
            if last == 's' || last == 'S' {
                proof! {
                    let name = first_part(rest);
                    lemma_unmarked(rest.skip(1));
                    assert(after_part(rest).len() == rest.len() - 1 - name.len());
                    assert(name.len() == after - next - 1);
                    assert(name.last() == rest[after - next - 1]);
                    lemma_no_plural(name);
                }
                return true;
            }
        }
        next = after;
    }
    false
}

/// The modifier of a call of `relative_time`, where it is written and may be read.
#[verus_spec(r =>
    ensures
        r matches Some(modifier) ==> name@ == "relative_time"@ && args@.len() == 2
            && written_text(args@[1]) == Some(modifier@),
        r is None ==> !is_moved(name@, args@),
)]
pub(super) fn moved_by<'a>(name: &str, args: &'a [Expr]) -> Option<&'a str> {
    if name != "relative_time" || args.len() != 2 {
        return None;
    }
    match &args[1].says {
        Says::Text(modifier) if !snaps_to_plural(modifier) => Some(modifier.as_str()),
        _ => None,
    }
}

/// Whether an expression is `now()`, whose time is there and whole.
#[verus_spec(r => ensures r ==> (of.says matches Says::Call(name, args) && is_now(name@, args@)))]
fn is_the_run(of: &Expr) -> bool {
    match &of.says {
        Says::Call(name, args) => name.as_str() == "now" && args.is_empty(),
        _ => false,
    }
}

/// A time cut to its second.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, t: int| #[trigger] worth(w, of, at, Value::Time(t)) && fits(to_second(t))
            ==> worth(w, r, at, Value::Time(to_second(t))),
)]
fn cut_to_second(of: Term) -> Term {
    proof_decl! { let ghost given = of; }
    let width = Duration::seconds(1);
    let args = vec![of];
    proof! { assert(args@ =~= seq![given]); }
    let call = Term::call("bin", args);
    proof_decl! { let ghost bare = call.formal(); }
    let r = call.with("width", width);
    proof! {
        assert forall|w: World, at: Scope, t: int| #[trigger] worth(w, given, at, Value::Time(t)) && fits(to_second(t))
            implies worth(w, r, at, Value::Time(to_second(t))) by {
            lemma_bin_worth(w, at, given, bare, r, t, width, to_second(t));
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// `now()`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "now"@, args@),
            args@.len() == 0,
        ensures
            made_said(*self, *table, *of, Made::Value(r)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the contract names them"
        )
    )]
    pub(super) fn now_call(&self, of: &Expr, args: &[Expr], table: &Table) -> Val {
        let now = Term::now();
        let r = a_time(now);
        proof! {
            assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Time(w.run.now)) by {
                lemma_now_worth(w, now, at);
            }
            lemma_now_said(*self, *table, *of, args@, r);
        }
        r
    }

    /// The time that a modifier gives from one that is there; Splunk's own answer where a
    /// module says none.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)),
            plainly(r.formal()),
            forall|on: On, w: World, at: Scope, start: int|
                #[trigger] asks_time(*old(self), on, w, at, from, modifier@, start) ==> worth(
                    w, r, at, Value::Time(relative(on, modifier@, start)->0)),
    )]
    fn moved_from(&mut self, from: Term, x: &Val, modifier: &str) -> Term {
        proof_decl! { let ghost start = *self; }
        let read = self.relative(from, modifier);
        proof! { self.lemma_stays_aside(start); }
        match read {
            Some(term) => term,
            None => {
                let args = vec![Argument::Of(x.plain()), Argument::Of(told_text(modifier))];
                moment(Term::boxed(Boxed::new(
                    "relative_time",
                    Why::Unsupported,
                    args,
                )))
            }
        }
    }

    /// The time that a modifier gives from a value, and nothing where that is no time.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)),
            plainly(r.formal()),
            modifier@.len() > 0 && reads_same(modifier@) ==> forall|on: On, w: World, at: Scope, a: Meant|
                #![trigger old(self).timely(on, w), told_val(*x, w, at, a)]
                told_val(*x, w, at, a) && moves_alike(on, a, modifier@) && old(self).timely(on, w)
                    && (run ==> is_whole(a)) ==> worth(w, r, at, moved_to(on, a, modifier@)),
    )]
    fn moved_term(&mut self, x: &Val, run: bool, modifier: &str) -> Term {
        proof_decl! { let ghost start = *self; }
        let own = x.term.again();
        proof_decl! { let ghost given = own; }
        let time = as_time(own, x.kind);
        proof_decl! { let ghost read = time; }
        let seen = time.again();
        proof_decl! { let ghost same = seen; }
        let from = if run { time } else { cut_to_second(time) };
        proof_decl! { let ghost first = from; }
        let moved = self.moved_from(from, x, modifier);
        proof_decl! { let ghost then = moved; }
        let asks = is_there(seen, true);
        proof_decl! { let ghost test = asks; }
        let r = if run { moved } else { only_where(asks, moved) };
        proof! {
            assert forall|on: On, w: World, at: Scope, a: Meant|
                #![trigger start.timely(on, w), told_val(*x, w, at, a)]
                told_val(*x, w, at, a) && moves_alike(on, a, modifier@) && start.timely(on, w)
                    && (run ==> is_whole(a)) && modifier@.len() > 0 && reads_same(modifier@) implies worth(w, r, at, moved_to(on, a, modifier@)) by {
                let v = time_read(a.v);
                lemma_time_from(*x, w, at, a, on, modifier@);
                assert(worth(w, given, at, a.v));
                assert(worth(w, read, at, v));
                assert(worth(w, same, at, v));
                if let Value::Time(t) = v {
                    if run {
                        lemma_whole_time(a);
                    }
                    assert(worth(w, first, at, Value::Time(to_second(t))));
                    assert(asks_time(start, on, w, at, first, modifier@, to_second(t)));
                    assert(worth(w, then, at, moved_to(on, a, modifier@)));
                    assert(one_case(w, test, then, at, true, moved_to(on, a, modifier@)));
                } else {
                    if run {
                        lemma_whole_time(a);
                    }
                    assert(true_when(w, test, at, false));
                }
            }
        }
        r
    }

    /// `relative_time(x, "…")`: the time cut to a second, moved and cut down as the modifier
    /// says, where `x` is one.
    #[verus_spec(r =>
        requires
            calls_it(*of, "relative_time"@, args@),
            args@.len() == 2,
            written_text(args@[1]) == Some(modifier@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn moved_call(
        &mut self,
        of: &Expr,
        args: &[Expr],
        modifier: &str,
        table: &Table,
    ) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let value = self.value(&args[0], table);
        proof_decl! { let ghost after = *self; }
        let run = is_the_run(&args[0]);
        let term = self.moved_term(&value, run, modifier);
        let r = a_time(term);
        proof! {
            self.lemma_aside_trans(after, start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, after, *self);
                lemma_moved_call(start, after, (*table, *of, args@), value, r, run, modifier@);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}

verus! {

/// What such a term is worth is what the meaning says of the call.
#[verifier::spinoff_prover]
proof fn lemma_moved_call(
    start: Lowering,
    after: Lowering,
    call: (Table, Expr, Seq<Expr>),
    x: Val,
    r: Val,
    run: bool,
    modifier: Text,
)
    requires
        after.stays_but_aside(start),
        calls_it(call.1, "relative_time"@, call.2),
        call.2.len() == 2,
        written_text(call.2[1]) == Some(modifier),
        value_said(start, call.0, call.2[0], x),
        is_a_time(r),
        run ==> (call.2[0].says matches Says::Call(name, args) && is_now(name@, args@)),
        modifier.len() > 0 && reads_same(modifier) ==> forall|on: On, w: World, at: Scope, a: Meant|

            #![trigger after.timely(on, w), told_val(x, w, at, a)]
            told_val(x, w, at, a) && moves_alike(on, a, modifier) && after.timely(on, w) && (run
                ==> is_whole(a)) ==> worth(w, r.term, at, moved_to(on, a, modifier)),
    ensures
        made_said(start, call.0, call.1, Made::Value(r)),
{
    hide(told_val);
    hide(value_said);
    hide(made_said);
    hide(moved_to);
    hide(reads_same);
    let (table, of, args) = call;
    if is_moved("relative_time"@, args) {
        assert forall|on: On, w: World, at: Scope|
            #![trigger start.timely(on, w), told_val(x, w, at, told_made(on, args[0]))]
            told_val(x, w, at, told_made(on, args[0])) && moves_alike(
                on,
                told_made(on, args[0]),
                modifier,
            ) && start.timely(on, w) implies worth(
            w,
            r.term,
            at,
            moved_to(on, told_made(on, args[0]), modifier),
        ) by {
            after.lemma_aside_fits(start, table, on, w, at);
            assert(after.timely(on, w));
            if run {
                if let Says::Call(_, none) = args[0].says {
                    lemma_now_made(on, args[0], none@);
                }
            }
        }
        lemma_moved_said(start, table, of, args, x, r, modifier);
    } else {
        lemma_not_moved(start, table, of, args);
    }
}

/// Nothing is said of a call with another modifier.
#[verifier::spinoff_prover]
proof fn lemma_not_moved(me: Lowering, table: Table, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "relative_time"@, args),
        !is_moved("relative_time"@, args),
    ensures
        forall|r: Made| #[trigger] made_said(me, table, of, r),
{
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "null" "true" "false" "tostring"
        "match" "cidrmatch" "mvfind" "mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "if" "case"
        "validate" "coalesce" "ifnull" "len" "length" "lower" "upper" "md5" "sha1" "sha256" "sha512"
        "trim" "ltrim" "rtrim" "substr" "mvappend" "strftime" "now" "relative_time"];
    lemma_uncovered(me, table, of);
}

/// Whether a value is a time without a part of a second.
spec fn is_whole(a: Meant) -> bool {
    a.v matches Value::Time(t) && to_second(t) == t
}

/// It is that time to a module.
proof fn lemma_whole_time(a: Meant)
    requires
        is_whole(a),
    ensures
        time_read(a.v) == a.v,
{
}

/// What such a value is as a time, and that the modifier gives one from there.
#[verifier::spinoff_prover]
proof fn lemma_time_from(x: Val, w: World, at: Scope, a: Meant, on: On, modifier: Text)
    requires
        told_val(x, w, at, a),
        moves_alike(on, a, modifier),
        reads_same(modifier),
    ensures
        worth(w, x.term, at, a.v),
        is_single(x.kind, a.v),
        time_read(a.v) is Time || time_read(a.v) is Missing,
        gone(a) ==> time_read(a.v) is Missing,
        time_read(a.v) matches Value::Time(t) ==> {
            &&& relative(on, modifier, to_second(t)) is Some
            &&& held(on, modifier, to_second(t))
            &&& fits(to_second(t))
        },
{
    hide(told_val);
    hide(modified);
    hide(relative);
    hide(reads_same);
    reveal(moves_alike);
    lemma_all_single(x, w, at, a);
    lemma_values(x, w, at, a);
    assert(is_single(x.kind, a.v)) by {
        reveal(all_single);
    }
    reveal(time_held);
    if let Value::Time(t) = time_read(a.v) {
        assert(reads_alike(a));
        assert(instant(a) == Some(Some(t)));
        lemma_modified(on, modifier, to_second(t));
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// `strptime(x, "…")`, which is Splunk's to say: it takes text after what it reads.
    #[verus_spec(r =>
        requires
            calls_it(*of, "strptime"@, args@),
            args@.len() == 2,
            written_text(args@[1]) == Some(format@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn parsed_call(
        &mut self,
        of: &Expr,
        args: &[Expr],
        format: &str,
        table: &Table,
    ) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let value = self.value(&args[0], table);
        let asks = settled(Boxed::new(
            "strptime",
            Why::Unsupported,
            two_args(&value, format),
        ));
        proof_decl! { let ghost boxed = asks; }
        let r = Val {
            check: Check::Num,
            ..any_value(Term::boxed(asks))
        };
        proof! {
            if cut_free(*self, start) {
                lemma_parsed_said(start, *table, *of, args@, value, r, boxed, format@);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}

/// A value and a text, as a box is given them.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            ==> args_give(w, r@, at, seq![side(a), Value::Str(text@)]),
)]
fn two_args(x: &Val, text: &str) -> Vec<Argument> {
    let own = x.plain();
    let second = told_text(text);
    proof_decl! { let ghost (first, last) = (own, second); }
    let r = vec![Argument::Of(own), Argument::Of(second)];
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            implies args_give(w, r@, at, seq![side(a), Value::Str(text@)]) by {
            lemma_side(*x, w, at, a);
            assert(worth(w, x.term, at, a.v));
            assert(worth(w, first, at, side(a)));
            let none = Seq::<Argument>::empty();
            assert(args_give(w, none, at, Seq::empty()));
            lemma_one_more_arg(w, none, at, Seq::empty(), first, side(a));
            lemma_one_more_arg(w, none.push(Argument::Of(first)), at, Seq::empty().push(side(a)), last, Value::Str(text@));
            assert(r@ =~= none.push(Argument::Of(first)).push(Argument::Of(last)));
            assert(seq![side(a), Value::Str(text@)] =~= Seq::empty().push(side(a)).push(Value::Str(text@)));
        }
    }
    r
}

/// The format of a call of `strptime`, where it is written.
#[verus_spec(r =>
    ensures
        r matches Some(format) ==> name@ == "strptime"@ && args@.len() == 2
            && written_text(args@[1]) == Some(format@),
        r is None ==> !is_parsed(name@, args@),
)]
pub(super) fn parsed_by<'a>(name: &str, args: &'a [Expr]) -> Option<&'a str> {
    if name != "strptime" || args.len() != 2 {
        return None;
    }
    match &args[1].says {
        Says::Text(format) => Some(format.as_str()),
        _ => None,
    }
}

/// A term as a column of times has it.
#[verus_spec(r =>
    ensures
        r.term == term,
        plainly(term.formal()) ==> is_a_time(r),
)]
fn a_time(term: Term) -> Val {
    Val {
        term,
        kind: Kind::Time,
        list: false,
        types: Types::of(Kind::Num),
        check: Check::Num,
        whole: false,
        whole_of: None,
    }
}
