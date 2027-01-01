//! A call of a function that the module does not translate: a box of its name and the
//! values of its arguments, as the meaning's `boxed` says.
#[cfg(verus_keep_ghost)]
use super::Val;
#[cfg(verus_keep_ghost)]
use super::among_said::lemma_box_holds;
#[cfg(verus_keep_ghost)]
use super::called_said::{
    calls_it, is_proved_call, lemma_argument_smaller, lemma_argument_taken, lemma_call_is,
    lemma_held_settled,
};
#[cfg(verus_keep_ghost)]
use super::extremes_said::is_extreme;
#[cfg(verus_keep_ghost)]
use super::listed_said::{is_appended, is_list_call};
#[cfg(verus_keep_ghost)]
use super::looked_said::is_looked;
#[cfg(verus_keep_ghost)]
use super::moved_said::{is_moved, is_parsed};
#[cfg(verus_keep_ghost)]
use super::numbers_said::{found_apart, is_number_call};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::{arg_gives, args_give, lemma_box_value, lemma_truth_is, lemma_value_said_stays};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, side};
use super::sums::Check;
#[cfg(verus_keep_ghost)]
use super::texts_said::is_text_call;
#[cfg(verus_keep_ghost)]
use super::timed_said::is_dated;
#[cfg(verus_keep_ghost)]
use super::zipped_said::is_zipped;
use super::{Made, any_value};
#[cfg(verus_keep_ghost)]
use super::{
    Meant, as_tested, asked, cut_free, lemma_cut_free_chain, made_said, told_condition,
    told_covered, told_known, told_made, told_truth, told_type, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, checked, column, known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{
    Ty, argument, boxed, call_made, chosen, is_condition, settled as held,
};
use crate::spl::plain::Expr;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::Says;
#[cfg(verus_keep_ghost)]
use crate::spl::table::Kind;
use crate::spl::table::Table;
use crate::spl::{Lowering, settled};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

verus! {

/// The functions whose row in the profile is a box that its arguments decide and that says
/// the same every time, but for `tobool`: the meaning takes it as a value and its row as a
/// condition.
pub(in crate::spl) open spec fn boxed_name(name: Seq<char>) -> bool {
    ||| name == "searchmatch"@
    ||| name == "isarray"@
    ||| name == "isdouble"@
    ||| name == "isjson"@
    ||| name == "ismv"@
    ||| name == "isobject"@
    ||| name == "json_has_key_exact"@
    ||| name == "geohex"@
    ||| name == "mvreverse"@
    ||| name == "isbool"@
    ||| name == "typeof"@
    ||| name == "mvrange"@
    ||| name == "commands"@
    ||| name == "printf"@
    ||| name == "ipmask"@
    ||| name == "toint"@
    ||| name == "todouble"@
    ||| name == "strptime"@
    ||| name == "json_extract"@
    ||| name == "json_extract_exact"@
    ||| name == "json_object"@
    ||| name == "json_array"@
    ||| name == "json_keys"@
    ||| name == "json_valid"@
    ||| name == "json_set"@
    ||| name == "json_set_exact"@
    ||| name == "json_append"@
    ||| name == "json_extend"@
    ||| name == "json_array_to_mv"@
    ||| name == "mv_to_json_array"@
    ||| name == "json"@
    ||| name == "json_delete"@
    ||| name == "json_entries"@
    ||| name == "toarray"@
    ||| name == "toobject"@
    ||| name == "tomv"@
    ||| name == "spath"@
    ||| name == "pow"@
    ||| name == "exp"@
    ||| name == "sigfig"@
    ||| name == "exact"@
    ||| name == "sum"@
    ||| name == "avg"@
    ||| name == "bit_not"@
    ||| name == "bit_shift_left"@
    ||| name == "bit_shift_right"@
    ||| name == "sinh"@
    ||| name == "cosh"@
    ||| name == "tanh"@
    ||| name == "asinh"@
    ||| name == "acosh"@
    ||| name == "atanh"@
    ||| name == "hypot"@
}

/// A call of one of them that no argument of is a condition: a box is given an undecided
/// condition as `false`, and the module has nothing there.
pub(in crate::spl) open spec fn is_boxed_call(name: Seq<char>, args: Seq<Expr>) -> bool {
    &&& boxed_name(name)
    &&& forall|i: int| 0 <= i < args.len() ==> !told_condition(#[trigger] args[i])
}

} // verus!
/// Whether a function is one of [`boxed_name`].
#[verus_spec(r => ensures r == boxed_name(name@))]
pub(super) fn is_boxed(name: &str) -> bool {
    name == "searchmatch"
        || name == "isarray"
        || name == "isdouble"
        || name == "isjson"
        || name == "ismv"
        || name == "isobject"
        || name == "json_has_key_exact"
        || name == "geohex"
        || name == "mvreverse"
        || name == "isbool"
        || name == "typeof"
        || name == "mvrange"
        || name == "commands"
        || name == "printf"
        || name == "ipmask"
        || name == "toint"
        || name == "todouble"
        || name == "strptime"
        || name == "json_extract"
        || name == "json_extract_exact"
        || name == "json_object"
        || name == "json_array"
        || name == "json_keys"
        || name == "json_valid"
        || name == "json_set"
        || name == "json_set_exact"
        || name == "json_append"
        || name == "json_extend"
        || name == "json_array_to_mv"
        || name == "mv_to_json_array"
        || name == "json"
        || name == "json_delete"
        || name == "json_entries"
        || name == "toarray"
        || name == "toobject"
        || name == "tomv"
        || name == "spath"
        || name == "pow"
        || name == "exp"
        || name == "sigfig"
        || name == "exact"
        || name == "sum"
        || name == "avg"
        || name == "bit_not"
        || name == "bit_shift_left"
        || name == "bit_shift_right"
        || name == "sinh"
        || name == "cosh"
        || name == "tanh"
        || name == "asinh"
        || name == "acosh"
        || name == "atanh"
        || name == "hypot"
}

/// Whether a function is a condition.
#[verus_spec(r => ensures r == is_condition(name@))]
fn asks_condition(name: &str) -> bool {
    name == "isnull"
        || name == "isnotnull"
        || name == "isnum"
        || name == "isstr"
        || name == "isint"
        || name == "isbool"
        || name == "isarray"
        || name == "isdouble"
        || name == "isjson"
        || name == "ismv"
        || name == "isobject"
        || name == "json_has_key_exact"
        || name == "like"
        || name == "match"
        || name == "cidrmatch"
        || name == "in"
        || name == "searchmatch"
        || name == "true"
        || name == "false"
}

/// The type that Splunk's check finds of what one of them gives, where it is no condition.
#[verus_spec(r =>
    requires
        boxed_name(name@),
        !is_condition(name@),
    ensures
        forall|types: Seq<Checked>| r.says() == #[trigger] meaning::values::typing::call_type(name@, types),
)]
fn boxed_check(name: &str) -> Check {
    proof! { lemma_boxed_is_no_other(name@); }
    if name == "pow" || name == "exp" || name == "strptime" {
        Check::Num
    } else if name == "printf" {
        Check::Str
    } else {
        Check::Any
    }
}

verus! {

/// The meaning says nothing of one of them but that it is a box.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_boxed_is_no_other(name: Seq<char>)
    requires
        boxed_name(name),
    ensures
        name != "if"@ && name != "case"@ && name != "validate"@ && name != "coalesce"@,
        name != "ifnull"@ && name != "nullif"@ && name != "null"@ && name != "min"@ && name
            != "max"@,
        name != "mvfilter"@ && name != "mvmap"@ && name != "split"@ && name != "mvzip"@,
        name != "true"@ && name != "false"@ && name != "isnull"@ && name != "isnotnull"@,
        !meaning::calls::texts::is_one(name),
        !meaning::calls::lists::is_one(name),
        !meaning::calls::conditions::is_one(name),
        !meaning::calls::numbers::is_one(name),
        !meaning::calls::times::is_one(name),
        meaning::values::typing::gives_text(name) == (name == "printf"@),
        meaning::values::typing::gives_number(name) == (name == "pow"@ || name == "exp"@ || name
            == "strptime"@),
{
    letters!["searchmatch" "isarray" "isdouble" "isjson" "ismv" "isobject" "json_has_key_exact" "geohex" "mvreverse" "isbool" "typeof" "mvrange" "commands" "printf" "ipmask" "toint" "todouble" "strptime" "json_extract" "json_extract_exact" "json_object" "json_array" "json_keys" "json_valid" "json_set" "json_set_exact" "json_append" "json_extend" "json_array_to_mv" "mv_to_json_array" "json" "json_delete" "json_entries" "toarray" "toobject" "tomv" "spath" "pow" "exp" "sigfig" "exact" "sum" "avg" "bit_not" "bit_shift_left" "bit_shift_right" "sinh" "cosh" "tanh" "asinh" "acosh" "atanh" "hypot" "if" "case" "validate" "coalesce" "ifnull" "nullif" "null" "true" "false" "mvfilter" "mvmap" "split" "mvzip" "min" "max" "lower" "upper" "trim" "ltrim" "rtrim" "substr" "replace" "urldecode" "mvjoin" "mvindex" "mvdedup" "mvsort" "mvappend" "tostring" "md5" "sha1" "sha256" "sha512" "strftime" "len" "length" "abs" "ceil" "ceiling" "floor" "ln" "log" "sqrt" "round" "sin" "cos" "tan" "asin" "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "now" "relative_time" "tonumber" "mvcount" "mvfind" "time" "random" "isint" "isnum" "isstr" "like" "match" "cidrmatch" "in" "isnull" "isnotnull"];
}

/// So a call of one is a box.
#[verifier::spinoff_prover]
proof fn lemma_boxed_made(on: meaning::On, name: Seq<char>, args: Seq<Meant>, written: Seq<Expr>)
    requires
        boxed_name(name),
    ensures
        call_made(on, name, args, written) == boxed(
            on,
            name,
            args.map_values(|a: Meant| argument(a)),
            is_condition(name),
        ),
{
    hide(boxed_name);
    hide(is_condition);
    assert(chosen(name, args) is None) by {
        lemma_boxed_is_no_other(name);
        reveal_strlit("true");
    }
    assert(meaning::calls::given(on, name, args, written) is None) by {
        lemma_boxed_is_no_other(name);
        reveal(meaning::calls::given);
    }
}

/// What is known of a call of one, and its type.
#[verifier::spinoff_prover]
proof fn lemma_boxed_known(cols: meaning::Layout, of: Expr, name: Seq<char>, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        boxed_name(name),
    ensures
        told_known(cols, of) == column(Kind::Text, !is_condition(name)),
        told_condition(of) == is_condition(name),
        !is_condition(name) ==> told_type(of) == if name == "pow"@ || name == "exp"@ || name
            == "strptime"@ {
            Checked::Num
        } else if name == "printf"@ {
            Checked::Str
        } else {
            Checked::Any
        },
{
    hide(boxed_name);
    hide(meaning::values::typing::argument_refused);
    hide(meaning::values::typing::written_refused);
    hide(meaning::values::typing::takes);
    lemma_boxed_is_no_other(name);
    reveal(told_known);
    reveal(told_condition);
    reveal(told_type);
}

/// What a box is given for an argument that is no condition.
spec fn given_as(on: meaning::On, of: Expr) -> Value {
    argument(told_made(on, of))
}

/// What the meaning says of a call of one.
#[verifier::spinoff_prover]
proof fn lemma_boxed_is(on: meaning::On, of: Expr, name: Seq<char>, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        boxed_name(name),
    ensures
        told_made(on, of) == held(
            on.cols,
            of,
            boxed(on, name, args.map_values(|e: Expr| given_as(on, e)), is_condition(name)),
        ),
{
    hide(boxed_name);
    hide(is_condition);
    hide(boxed);
    hide(held);
    hide(call_made);
    lemma_boxed_is_no_other(name);
    lemma_call_is(on, of, name, args);
    let values = args.map_values(|e: Expr| told_made(on, e));
    lemma_boxed_made(on, name, values, args);
    assert(values.map_values(|a: Meant| argument(a)) =~= args.map_values(
        |e: Expr| given_as(on, e),
    ));
}

/// Whether an argument is what is made of a part: of a value its term, as Splunk has it.
spec fn made_as(of: Made, r: Argument) -> bool {
    of matches Made::Value(v) ==> (r matches Argument::Of(t) && (plainly(v.term.formal())
        ==> plainly(t.formal())) && forall|w: World, at: Scope, x: Value| #[trigger]
        worth(w, v.term, at, x) ==> worth(w, t, at, as_tested(v.kind, x)))
}

/// What is asked of the arguments: each that is covered is made as it says.
spec fn all_made(
    me: Lowering,
    table: Table,
    args: Seq<Expr>,
    made: Seq<Made>,
    r: Seq<Argument>,
) -> bool {
    &&& made.len() == r.len()
    &&& forall|k: int| 0 <= k < r.len() ==> made_said(me, table, args[k], #[trigger] made[k])
    &&& forall|k: int| 0 <= k < r.len() ==> made_as(made[k], #[trigger] r[k])
}

/// At a row that is asked, the box is given what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_boxed_given(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Seq<char>,
    args: Seq<Expr>,
    made: Seq<Made>,
    r: Seq<Argument>,
    on: meaning::On,
    w: World,
    at: Scope,
)
    requires
        calls_it(of, name, args),
        boxed_name(name),
        is_proved_call(name, args) ==> is_boxed_call(name, args),
        all_made(me, table, args, made, r),
        r.len() == args.len(),
        told_covered(table.layout(me.elements()), of),
        asked(me, table, on, w, at),
        told_reach(on, of),
    ensures
        args_give(w, r, at, args.map_values(|e: Expr| given_as(on, e))),
{
    hide(boxed_name);
    let cols = table.layout(me.elements());
    let values = args.map_values(|e: Expr| given_as(on, e));
    assert forall|i: int| 0 <= i < r.len() implies arg_gives(w, #[trigger] r[i], at, values[i]) by {
        lemma_argument_taken(cols, of, name, args, i);
        assert(is_boxed_call(name, args));
        lemma_reach_part(on, of, i);
        let m = made[i];
        assert(made_said(me, table, args[i], m));
        assert(made_as(m, r[i]));
        assert(!told_condition(args[i]));
        assert(m is Value);
        let v = match m {
            Made::Value(v) => v,
            Made::Test(_) => arbitrary(),
        };
        let a = told_made(on, args[i]);
        assert(told_val(v, w, at, a) && !(a.ty is Bool));
        lemma_side(v, w, at, a);
    }
}

/// A call of one that no other proof takes is proved only as a box.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_boxed_only(name: Seq<char>, args: Seq<Expr>)
    requires
        boxed_name(name),
        !is_parsed(name, args),
        !is_text_call(name, args),
        !is_extreme(name, args),
        !is_number_call(name, args) || found_apart(name, args),
        !is_list_call(name, args),
        !is_appended(name, args),
        !is_dated(name, args),
        !is_moved(name, args),
        !is_looked(name, args),
        !is_zipped(name, args),
    ensures
        is_proved_call(name, args) ==> is_boxed_call(name, args),
{
    hide(boxed_name);
    lemma_boxed_is_no_other(name);
}

/// A box that gives a value.
#[verifier::spinoff_prover]
proof fn lemma_boxed_value(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Seq<char>,
    args: Seq<Expr>,
    made: Seq<Made>,
    asks: Boxed,
    r: Val,
)
    requires
        calls_it(of, name, args),
        boxed_name(name),
        is_proved_call(name, args) ==> is_boxed_call(name, args),
        !is_condition(name),
        all_made(me, table, args, made, asks.args@),
        asks.args@.len() == args.len(),
        asks.name@ == name,
        super::said::is_settled(asks),
        plainly(r.term.formal()),
        r.kind is Text && r.list && r.types.field && r.whole_of is None,
        forall|types: Seq<Checked>|
            r.check.says() == #[trigger] meaning::values::typing::call_type(name, types),
        forall|x: opentide_semantics::module::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches opentide_semantics::module::Term::Opaque(
                call,
            ) && crate::made::box_says(asks, call)),
    ensures
        value_said(me, table, of, r),
{
    hide(boxed_name);
    hide(is_condition);
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        lemma_boxed_known(cols, of, name, args);
        assert(r.check.says() == told_type(of)) by {
            reveal(told_type);
        }
        assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            let values = args.map_values(|e: Expr| given_as(on, e));
            lemma_boxed_given(me, table, of, name, args, made, asks.args@, on, w, at);
            lemma_box_value(on, w, at, r, asks, values);
            lemma_boxed_is(on, of, name, args);
            let m = boxed(on, name, values, false);
            assert(m.ty is Field);
            assert(on.cols == cols) by {
                assert(me.fits(table, on, w, at));
            }
            reveal(told_known);
            lemma_held_settled(on.cols, of, m, true);
        }
    }
}

/// A box that is a condition.
#[verifier::spinoff_prover]
proof fn lemma_boxed_test(
    me: Lowering,
    table: Table,
    of: Expr,
    name: Seq<char>,
    args: Seq<Expr>,
    made: Seq<Made>,
    asks: Boxed,
    r: crate::form::Predicate,
)
    requires
        calls_it(of, name, args),
        boxed_name(name),
        is_proved_call(name, args) ==> is_boxed_call(name, args),
        is_condition(name),
        all_made(me, table, args, made, asks.args@),
        asks.args@.len() == args.len(),
        asks.name@ == name,
        super::said::is_settled(asks),
        forall|p: opentide_semantics::module::Predicate| #[trigger]
            crate::made::says(r.formal(), p) ==> (
            p matches opentide_semantics::module::Predicate::Truth(x) && (
            x matches opentide_semantics::module::Term::Opaque(call) && crate::made::box_says(
                asks,
                call,
            ))),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    hide(boxed_name);
    hide(is_condition);
    let cols = table.layout(me.elements());
    lemma_boxed_known(cols, of, name, args);
    if told_covered(cols, of) {
        assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies crate::told::true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            let values = args.map_values(|e: Expr| given_as(on, e));
            lemma_boxed_given(me, table, of, name, args, made, asks.args@, on, w, at);
            lemma_box_holds(on, w, at, r, asks, values);
            lemma_boxed_is(on, of, name, args);
            lemma_truth_is(on, of);
            reveal(meaning::values::boxed);
            reveal(meaning::values::settled);
        }
    }
}

} // verus!
#[verus_verify]
impl Lowering<'_> {
    /// A call of a function that the module does not translate: a box of the values of its
    /// arguments, and of a condition's whether it holds.
    #[verus_spec(r =>
        requires
            calls_it(*of, name@, args@),
            boxed_name(name@),
            is_proved_call(name@, args@) ==> is_boxed_call(name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, r),
        decreases *of, 2int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn boxed_call(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Made {
        proof_decl! { let ghost start = *self; let ghost mut made = Seq::<Made>::empty(); }
        proof! { old(self).lemma_aside_self(); }
        let mut given: Vec<Argument> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                start == *old(self),
                calls_it(*of, name@, args@),
                boxed_name(name@),
                is_proved_call(name@, args@) ==> is_boxed_call(name@, args@),
                self.stays_but_aside(start),
                given@.len() == i,
                made.len() == i,
                cut_free(*self, start) ==> all_made(start, *table, args@, made, given@),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost (before, had, were) = (*self, given@, made); }
            proof! { lemma_argument_smaller(*of, i as int); }
            let part = self.made(&args[i], table);
            proof_decl! { let ghost now = part; }
            let one = match part {
                Made::Value(v) => Argument::Of(v.plain()),
                Made::Test(t) => Argument::Of(Term::bool(t)),
            };
            given.push(one);
            proof! {
                made = were.push(now);
                self.lemma_aside_trans(before, start);
                if cut_free(*self, start) {
                    lemma_cut_free_chain(start, before, *self);
                    lemma_made_said_stays(before, start, *table, args@[i as int], now);
                    assert forall|k: int| 0 <= k < i + 1 implies made_said(start, *table, args@[k], #[trigger] made[k]) && made_as(made[k], given@[k]) by {
                        if k < i {
                            assert(made[k] == were[k] && given@[k] == had[k]);
                        }
                    }
                }
            }
            i += 1;
        }
        let asks = settled(Boxed::new(name, Why::Unsupported, given));
        proof_decl! { let ghost asked_of = asks; }
        if asks_condition(name) {
            let r = self.unsure(asks);
            proof! {
                if cut_free(*self, start) {
                    lemma_boxed_test(start, *table, *of, name@, args@, made, asked_of, r);
                }
            }
            return Made::Test(r);
        }
        let mut r = any_value(Term::boxed(asks));
        r.check = boxed_check(name);
        proof! {
            if cut_free(*self, start) {
                lemma_boxed_value(start, *table, *of, name@, args@, made, asked_of, r);
            }
        }
        Made::Value(r)
    }
}

verus! {

/// What is made of a part stays said of a state before.
#[verifier::spinoff_prover]
proof fn lemma_made_said_stays(me: Lowering, was: Lowering, table: Table, of: Expr, r: Made)
    requires
        me.stays_but_aside(was),
        made_said(me, table, of, r),
    ensures
        made_said(was, table, of, r),
{
    me.lemma_aside_elements(was);
    match r {
        Made::Value(v) => lemma_value_said_stays(me, was, table, of, v),
        Made::Test(t) => {
            if told_covered(table.layout(was.elements()), of) {
                super::connected::lemma_test_said_stays(me, was, table, of, t);
                assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
                    asked(was, table, on, w, at) && told_reach(on, of) implies told_made(
                    on,
                    of,
                ).ty is Bool by {
                    me.lemma_aside_fits(was, table, on, w, at);
                    assert(asked(me, table, on, w, at));
                }
            }
        },
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    /// The names are those of the profile's rows that are such a box, and no other.
    #[test]
    fn the_boxes_are_those_of_the_profile() {
        let rows: toml::Table = toml::from_str(opentide_dataset::text!(
            "data/catalogs/spl/mir/functions.toml"
        ))
        .unwrap();
        for row in rows["row"].as_array().unwrap() {
            let decided = row.get("box").is_some_and(|b| {
                b["reads"].as_str() == Some("args") && b["same_answer"].as_str() == Some("always")
            });
            let of_eval = row["of"].as_str() == Some("eval");
            for name in row["names"].as_array().unwrap() {
                let name = name.as_str().unwrap();
                let listed = of_eval && decided && name != "tobool";
                if of_eval {
                    assert_eq!(is_boxed(name), listed, "{name}");
                }
                if listed {
                    assert_eq!(row["box"]["why"].as_str(), Some("unsupported"), "{name}");
                    let bool = row.get("gives").and_then(|g| g.as_str()) == Some("bool");
                    assert_eq!(asks_condition(name), bool, "{name}");
                }
            }
        }
        assert_eq!(
            rows["row"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|row| row["of"].as_str() == Some("eval"))
                .flat_map(|row| row["names"].as_array().unwrap())
                .filter(|name| is_boxed(name.as_str().unwrap()))
                .count(),
            53
        );
    }
}
