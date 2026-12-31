//! What the functions that choose give, `if`, `case`, `validate`, `coalesce` and `ifnull`:
//! each picks one of some values, by what holds of the row.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_taken, lemma_call_is};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::lemma_truth_is;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, typed};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Types, Val, asked, has, held_by, made_said, told_condition, told_covered,
    told_known, told_made, told_truth, told_type, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{decided, holds, nothing, some};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{
    Checked, call_type, checked, column, either, known, one_column, one_of, picked,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, call_made, first_there, paired, settled};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, is_of, plain};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::Expr;
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The calls that choose a value and are proved.
pub(in crate::spl) open spec fn chooses(name: Seq<char>, n: nat) -> bool {
    ||| name == "if"@ && n == 3
    ||| by_pairs(name) && n >= 2 && n % 2 == 0
    ||| first_of(name) && n >= 1
}

/// `case` and `validate`, which take pairs of a condition and a value.
pub(in crate::spl) open spec fn by_pairs(name: Seq<char>) -> bool {
    name == "case"@ || name == "validate"@
}

/// `coalesce` and `ifnull`, which give the first value that is there.
pub(in crate::spl) open spec fn first_of(name: Seq<char>) -> bool {
    name == "coalesce"@ || name == "ifnull"@
}

// ---- What is picked
/// The place of the first that holds; their number without one.
pub(in crate::spl) open spec fn place_of(so: Seq<bool>) -> int
    decreases so.len(),
{
    if so.len() == 0 {
        0
    } else if so[0] {
        0
    } else {
        1 + place_of(so.skip(1))
    }
}

/// The value at the place of the first that holds, nothing where there is none.
pub(in crate::spl) open spec fn pick(so: Seq<bool>, of: Seq<Meant>) -> Meant {
    if 0 <= place_of(so) < of.len() {
        of[place_of(so)]
    } else {
        nothing()
    }
}

/// What the place is.
pub(in crate::spl) proof fn lemma_place(so: Seq<bool>)
    ensures
        0 <= place_of(so) <= so.len(),
        forall|i: int| 0 <= i < place_of(so) ==> !so[i],
        place_of(so) < so.len() ==> so[place_of(so)],
    decreases so.len(),
{
    if so.len() > 0 && !so[0] {
        let rest = so.skip(1);
        lemma_place(rest);
        assert forall|i: int| 0 <= i < place_of(so) implies !so[i] by {
            if i > 0 {
                assert(rest[i - 1] == so[i]);
            }
        }
    }
}

/// Which condition of each pair is as wanted.
pub(in crate::spl) open spec fn wanted_of(args: Seq<Meant>, wanted: bool) -> Seq<bool> {
    Seq::new(args.len() / 2, |i: int| holds(args[2 * i]) == wanted)
}

/// The value of each pair.
pub(in crate::spl) open spec fn second_of<T>(args: Seq<T>) -> Seq<T> {
    Seq::new(args.len() / 2, |i: int| args[2 * i + 1])
}

/// `case` picks the value of the first pair that is as wanted.
#[verifier::spinoff_prover]
proof fn lemma_paired(args: Seq<Meant>, wanted: bool)
    requires
        args.len() % 2 == 0,
    ensures
        paired(args, wanted) == pick(wanted_of(args, wanted), second_of(args)),
    decreases args.len(),
{
    hide(holds);
    let so = wanted_of(args, wanted);
    if args.len() >= 2 {
        let rest = args.skip(2);
        lemma_paired(rest, wanted);
        lemma_place(wanted_of(rest, wanted));
        assert(so.skip(1) =~= wanted_of(rest, wanted));
        assert(second_of(args).skip(1) =~= second_of(rest));
        assert(so[0] == (holds(args[0]) == wanted));
        if so[0] {
            assert(second_of(args)[0] == args[1]);
        } else {
            let k = place_of(so.skip(1));
            if k < second_of(rest).len() {
                assert(second_of(args).skip(1)[k] == second_of(args)[k + 1]);
            }
        }
    }
}

/// Which values are there.
pub(in crate::spl) open spec fn there_of(args: Seq<Meant>) -> Seq<bool> {
    args.map_values(|a: Meant| some(a.v))
}

/// `coalesce` picks the first value that is there.
#[verifier::spinoff_prover]
proof fn lemma_first_there(args: Seq<Meant>)
    ensures
        first_there(args) == pick(there_of(args), args),
    decreases args.len(),
{
    hide(some);
    if args.len() > 0 {
        let rest = args.skip(1);
        lemma_first_there(rest);
        lemma_place(there_of(rest));
        assert(there_of(args).skip(1) =~= there_of(rest));
        assert(there_of(args)[0] == some(args[0].v));
    }
}

// ---- What is known of one of some values
/// What is known of each of some values.
pub(in crate::spl) open spec fn columns_of(of: Seq<Val>) -> Seq<Column> {
    of.map_values(|v: Val| column(v.kind, v.list))
}

/// The type of each.
pub(in crate::spl) open spec fn types_in(of: Seq<Val>) -> Seq<Checked> {
    of.map_values(|v: Val| v.check.says())
}

/// Whether as much is known of two columns.
spec fn alike(a: Column, b: Column) -> bool {
    a.kind == b.kind && a.list == b.list
}

/// The place of a part that is so many steps on.
#[verifier::opaque]
spec fn spot(from: int, step: int, k: int) -> int {
    from + step * k
}

/// Every second of some is, from the first on, what is known of these.
proof fn lemma_strided(
    all: (Seq<Column>, Seq<Checked>),
    these: (Seq<Column>, Seq<Checked>),
    from: int,
    step: int,
    i: int,
)
    requires
        0 <= from,
        0 < step,
        0 <= i <= these.0.len(),
        all.0.len() == all.1.len(),
        these.0.len() == these.1.len(),
        forall|k: int|
            #![trigger these.0[k]]
            #![trigger spot(from, step, k)]
            0 <= k < these.0.len() ==> spot(from, step, k) < all.0.len() && alike(
                these.0[k],
                all.0[spot(from, step, k)],
            ) && these.1[k] == all.1[spot(from, step, k)],
        spot(from, step, these.0.len() as int) >= all.0.len(),
    ensures
        match (
            one_column(all.0, all.1, spot(from, step, i), step),
            one_column(these.0, these.1, i, 1),
        ) {
            (Some(a), Some(b)) => alike(a, b),
            (None, None) => true,
            _ => false,
        },
        one_of(all.1, spot(from, step, i), step) == one_of(these.1, i, 1),
    decreases these.0.len() - i,
{
    assert(spot(from, step, i) >= 0 && spot(from, step, i + 1) == spot(from, step, i) + step) by {
        reveal(spot);
        assert(from + step * i >= 0) by (nonlinear_arith)
            requires
                0 <= from,
                0 < step,
                0 <= i,
        ;
        assert(from + step * (i + 1) == from + step * i + step) by (nonlinear_arith);
    }
    if i < these.0.len() {
        lemma_strided(all, these, from, step, i + 1);
        assert(alike(these.0[i], all.0[spot(from, step, i)]));
    }
}

/// Whether a value that is picked from these is as this says: its kind, whether it has
/// several values, its type before there is a row and those it may have when there is.
pub(in crate::spl) open spec fn is_one_of(
    kind: Kind,
    list: bool,
    types: Types,
    of: Seq<Val>,
) -> bool {
    &&& forall|i: int|
        #![trigger of[i]]
        0 <= i < of.len() && !(of[i].check is Null) ==> {
            &&& kind is Text || of[i].kind == kind
            &&& of[i].list ==> list
        }
    &&& forall|i: int, ty: Ty|
        0 <= i < of.len() && #[trigger] has(of[i].types, ty) ==> has(types, ty)
}

/// What is known of one of some is known of each that is not `null()`.
pub(in crate::spl) proof fn lemma_picked_holds(of: Seq<Val>, i: int, k: int)
    requires
        0 <= i <= k < of.len(),
        !(of[k].check is Null),
    ensures
        ({
            let all = one_column(columns_of(of), types_in(of), i, 1);
            &&& all is Some
            &&& all->0.kind is Text || of[k].kind == all->0.kind
            &&& of[k].list ==> all->0.list
        }),
    decreases k - i,
{
    assert(columns_of(of)[i] == column(of[i].kind, of[i].list));
    assert(types_in(of)[i] == of[i].check.says());
    if i < k {
        lemma_picked_holds(of, i + 1, k);
    }
}

/// `null()` alone has the type of nothing: such a value is never there.
pub(in crate::spl) open spec fn nulls_empty(of: Seq<Val>) -> bool {
    forall|i: int|
        #![trigger of[i]]
        0 <= i < of.len() && of[i].check is Null ==> of[i].types == (Types {
            field: false,
            num: false,
            text: false,
        })
}

/// Whether some values are what the meaning gives at a row.
pub(in crate::spl) open spec fn told_vals(
    of: Seq<Val>,
    w: World,
    at: Scope,
    a: Seq<Meant>,
) -> bool {
    &&& of.len() == a.len()
    &&& forall|i: int| 0 <= i < of.len() ==> told_val(#[trigger] of[i], w, at, a[i])
}

/// A value where its column is of times, else as Splunk has it.
pub(in crate::spl) open spec fn as_known(kind: Kind, v: Value) -> Value {
    if kind is Time {
        v
    } else {
        plain(v)
    }
}

/// A value that is picked is one that the call's column can hold.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_picked_held(
    of: Seq<Val>,
    w: World,
    at: Scope,
    a: Seq<Meant>,
    so: Seq<bool>,
    r: Val,
)
    requires
        told_vals(of, w, at, a),
        nulls_empty(of),
        is_one_of(r.kind, r.list, r.types, of),
        r.whole_of is None,
        plainly(r.term.formal()),
        worth(w, r.term, at, as_known(r.kind, pick(so, a).v)),
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i].ty is Bool),
    ensures
        told_val(r, w, at, Meant { v: as_known(r.kind, pick(so, a).v), ty: pick(so, a).ty }),
{
    let k = place_of(so);
    let made = pick(so, a);
    let v = as_known(r.kind, made.v);
    lemma_place(so);
    if k < a.len() {
        let x = of[k];
        assert(told_val(x, w, at, a[k]));
        lemma_side(x, w, at, a[k]);
        if a[k].v is Missing {
            assert(listed(v) == seq![v]);
        } else {
            assert(has(x.types, a[k].ty));
            assert(!(x.check is Null));
            if !(a[k].v is List) {
                assert(listed(a[k].v)[0] == a[k].v);
                assert(is_of(x.kind, listed(a[k].v)[0]));
                assert(listed(v) =~= seq![v]);
            } else {
                assert(v == a[k].v);
                assert forall|i: int| 0 <= i < listed(v).len() implies is_of(
                    r.kind,
                    #[trigger] listed(v)[i],
                ) by {
                    assert(is_of(x.kind, listed(a[k].v)[i]));
                }
            }
        }
    } else {
        assert(listed(v) == seq![v]);
    }
}

/// What a call settles is a value as its column has it.
#[verifier::spinoff_prover]
proof fn lemma_settled_known(
    cols: Layout,
    of: Expr,
    vals: Seq<Val>,
    w: World,
    at: Scope,
    a: Seq<Meant>,
    so: Seq<bool>,
)
    requires
        told_vals(vals, w, at, a),
    ensures
        settled(cols, of, pick(so, a)) == (Meant {
            v: as_known(known(cols, of).kind, pick(so, a).v),
            ty: pick(so, a).ty,
        }),
{
    hide(known);
    let k = place_of(so);
    lemma_place(so);
    if k < a.len() {
        assert(told_val(vals[k], w, at, a[k]));
        if let Value::List(items) = a[k].v {
            assert forall|i: int| 0 <= i < items.len() implies plain(#[trigger] items[i])
                == items[i] by {
                assert(listed(a[k].v)[i] == items[i]);
                assert(is_of(vals[k].kind, listed(a[k].v)[i]));
            }
            assert(items.map_values(|v: Value| plain(v)) =~= items);
        }
    }
}

// ---- The calls
/// What decides which value is picked: a condition of each value, but for the last of `if`.
pub(in crate::spl) open spec fn so_of(name: Seq<char>, args: Seq<Meant>) -> Seq<bool> {
    if name == "if"@ {
        seq![holds(args[0])]
    } else if by_pairs(name) {
        wanted_of(args, name == "case"@)
    } else {
        there_of(args)
    }
}

/// The values one of which is picked.
pub(in crate::spl) open spec fn vals_of<T>(name: Seq<char>, args: Seq<T>) -> Seq<T> {
    if name == "if"@ {
        seq![args[1], args[2]]
    } else if by_pairs(name) {
        second_of(args)
    } else {
        args
    }
}

/// What the meaning says of such a call.
#[verifier::spinoff_prover]
proof fn lemma_chosen(on: On, name: Seq<char>, args: Seq<Meant>, written: Seq<Expr>)
    requires
        chooses(name, args.len()),
    ensures
        call_made(on, name, args, written) == pick(so_of(name, args), vals_of(name, args)),
{
    hide(pick);
    hide(holds);
    letters!["if" "case" "validate" "coalesce" "ifnull"];
    if name == "if"@ {
        reveal(pick);
        let so = so_of(name, args);
        lemma_place(so);
        assert(so.len() == 1 && so[0] == holds(args[0]));
        assert(vals_of(name, args)[0] == args[1] && vals_of(name, args)[1] == args[2]);
    } else if by_pairs(name) {
        lemma_paired(args, name == "case"@);
    } else {
        lemma_first_there(args);
    }
}

/// What `r` says is known of the value of a call.
pub(in crate::spl) open spec fn fixed_by(name: Seq<char>, of: Seq<Val>, r: Val) -> bool {
    let (columns, types) = (columns_of(of), types_in(of));
    let all = if name == "if"@ {
        crate::spl::meaning::values::typing::either_column(
            if types[0] is Null {
                columns[1]
            } else {
                columns[0]
            },
            if types[1] is Null {
                columns[0]
            } else {
                columns[1]
            },
        )
    } else {
        picked(columns, types, 0, 1)
    };
    &&& r.kind == all.kind && r.list == all.list
    &&& r.check.says() == (if name == "validate"@ {
        Checked::Str
    } else if name == "if"@ {
        either(types[0], types[1])
    } else {
        one_of(types, 0, 1)
    })
}

/// What is known of the arguments of a call.
spec fn args_known(cols: Layout, args: Seq<Expr>) -> (Seq<Column>, Seq<Checked>) {
    (args.map_values(|e: Expr| told_known(cols, e)), args.map_values(|e: Expr| told_type(e)))
}

/// Whether two lists of types are one.
spec fn same_types(a: Seq<Checked>, b: Seq<Checked>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
}

/// Whether the same is known of two lists of parts.
spec fn same_known(a: Seq<Column>, t: Seq<Checked>, b: Seq<Column>, u: Seq<Checked>) -> bool {
    a.len() == b.len() && same_types(t, u) && forall|i: int| 0 <= i < a.len() ==> a[i] == b[i]
}

/// What is known of a call that chooses, by what is known of its arguments.
#[verifier::spinoff_prover]
proof fn lemma_choice_known(cols: Layout, of: Expr, name: Seq<char>, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        chooses(name, args.len()),
    ensures
        ({
            let (columns, types) = args_known(cols, args);
            told_known(cols, of) == if name == "if"@ {
                crate::spl::meaning::values::typing::either_column(
                    if types[1] is Null {
                        columns[2]
                    } else {
                        columns[1]
                    },
                    if types[2] is Null {
                        columns[1]
                    } else {
                        columns[2]
                    },
                )
            } else if by_pairs(name) {
                picked(columns, types, 1, 2)
            } else {
                picked(columns, types, 0, 1)
            }
        }),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(crate::spl::meaning::values::typing::function_column);
    hide(crate::spl::meaning::values::typing::either_column);
    hide(call_type);
    hide(picked);
    letters!["if" "case" "validate" "coalesce" "ifnull" "mvfilter" "mvmap"];
    reveal(told_known);
    reveal(told_type);
    let (columns, types) = args_known(cols, args);
    assert forall|c: Seq<Column>, t: Seq<Checked>, from: int, step: int|
        same_known(c, t, columns, types) implies #[trigger] picked(c, t, from, step) == picked(
        columns,
        types,
        from,
        step,
    ) by {
        assert(c =~= columns);
        assert(t =~= types);
    }
}

/// Its type before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_choice_type(cols: Layout, of: Expr, name: Seq<char>, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        chooses(name, args.len()),
    ensures
        ({
            let types = args_known(cols, args).1;
            told_type(of) == if name == "if"@ {
                either(types[1], types[2])
            } else if name == "case"@ {
                one_of(types, 1, 2)
            } else if name == "validate"@ {
                Checked::Str
            } else {
                one_of(types, 0, 1)
            }
        }),
        told_condition(of) == (told_type(of) is Bool),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(call_type);
    hide(one_of);
    hide(either);
    reveal(told_type);
    reveal(told_condition);
    let types = args_known(cols, args).1;
    assert forall|t: Seq<Checked>| same_types(t, types) implies #[trigger] call_type(name, t)
        == call_type(name, types) by {
        assert(t =~= types);
    }
    lemma_choice_given(name, types);
}

/// The type of a call by its name.
#[verifier::spinoff_prover]
proof fn lemma_choice_given(name: Seq<char>, types: Seq<Checked>)
    requires
        chooses(name, types.len()),
    ensures
        call_type(name, types) == if name == "if"@ {
            either(types[1], types[2])
        } else if name == "case"@ {
            one_of(types, 1, 2)
        } else if name == "validate"@ {
            Checked::Str
        } else {
            one_of(types, 0, 1)
        },
{
    hide(one_of);
    letters!["if" "case" "validate" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "isnull" "isnotnull" "isnum" "isstr" "isint" "isbool" "isdouble" "ismv" "like" "match"
        "cidrmatch" "in" "searchmatch" "lookup" "true" "false"];
    letters!["lower" "upper" "len" "substr" "replace" "trim" "ltrim" "rtrim" "urldecode" "md5" "sha1"
        "sha256" "sha512" "tostring" "strftime" "mvjoin" "printf" "typeof" "spath"];
    letters!["abs" "ceil" "ceiling" "floor" "exact" "exp" "ln" "log" "pow" "round" "sigfig" "sqrt" "pi" "random"
        "tonumber" "mvcount" "mvfind" "length" "strptime" "relative_time" "now" "time" "sin" "cos"
        "tan" "asin" "acos" "atan" "atan2" "bit_and" "bit_or" "bit_xor"];
}

/// What `r` says is known is what is known of the call.
#[verifier::spinoff_prover]
proof fn lemma_choice_fixed(
    cols: Layout,
    of: Expr,
    name: Seq<char>,
    args: Seq<Expr>,
    vals: Seq<Val>,
    r: Val,
)
    requires
        calls_it(of, name, args),
        chooses(name, args.len()),
        vals.len() == vals_of(name, args).len(),
        forall|i: int|
            #![trigger vals[i]]
            0 <= i < vals.len() ==> {
                let e = vals_of(name, args)[i];
                &&& vals[i].kind == told_known(cols, e).kind
                &&& vals[i].list == told_known(cols, e).list
                &&& vals[i].check.says() == told_type(e)
            },
        fixed_by(name, vals, r),
    ensures
        r.kind == told_known(cols, of).kind,
        r.list == told_known(cols, of).list,
        r.check.says() == told_type(of),
        !told_condition(of),
{
    lemma_choice_known(cols, of, name, args);
    lemma_choice_type(cols, of, name, args);
    let all = args_known(cols, args);
    let these = (columns_of(vals), types_in(vals));
    reveal(spot);
    letters!["if" "case" "validate" "coalesce" "ifnull"];
    if name == "if"@ {
        assert(vals_of(name, args)[0] == args[1] && vals_of(name, args)[1] == args[2]);
        assert(these.1[0] == vals[0].check.says() && these.1[1] == vals[1].check.says());
        assert(alike(these.0[0], all.0[1]) && alike(these.0[1], all.0[2]));
    } else if by_pairs(name) {
        assert forall|k: int|
            #![trigger these.0[k]]
            #![trigger spot(1, 2, k)]
            0 <= k < these.0.len() implies spot(1, 2, k) < all.0.len() && alike(
            these.0[k],
            all.0[spot(1, 2, k)],
        ) && these.1[k] == all.1[spot(1, 2, k)] by {
            assert(vals_of(name, args)[k] == args[spot(1, 2, k)]);
            assert(vals[k].kind == told_known(cols, args[spot(1, 2, k)]).kind);
        }
        lemma_strided(all, these, 1, 2, 0);
    } else {
        assert forall|k: int|
            #![trigger these.0[k]]
            #![trigger spot(0, 1, k)]
            0 <= k < these.0.len() implies spot(0, 1, k) < all.0.len() && alike(
            these.0[k],
            all.0[spot(0, 1, k)],
        ) && these.1[k] == all.1[spot(0, 1, k)] by {
            assert(vals_of(name, args)[k] == args[spot(0, 1, k)]);
            assert(vals[k].kind == told_known(cols, args[spot(0, 1, k)]).kind);
        }
        lemma_strided(all, these, 0, 1, 0);
    }
}

/// Whether some tests hold as these say, at a row.
pub(in crate::spl) open spec fn all_true(
    w: World,
    of: Seq<Predicate>,
    at: Scope,
    so: Seq<bool>,
) -> bool {
    &&& of.len() == so.len()
    &&& forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, so[i])
}

/// The conditions that a call asks, one after the other.
pub(in crate::spl) open spec fn asks_of(name: Seq<char>, args: Seq<Expr>) -> Seq<Expr> {
    if name == "if"@ {
        seq![args[0]]
    } else if by_pairs(name) {
        Seq::new(args.len() / 2, |i: int| args[2 * i])
    } else {
        Seq::empty()
    }
}

/// Whether a test says that a condition is as wanted.
pub(in crate::spl) open spec fn asked_so(
    me: Lowering,
    table: Table,
    of: Expr,
    wanted: bool,
    r: Predicate,
) -> bool {
    told_covered(table.layout(me.elements()), of) ==> forall|on: On, w: World, at: Scope|
     #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) ==> true_when(
            w,
            r,
            at,
            told_truth(on, of) == wanted,
        )
}

/// What `r` is worth where one of these values is picked, by the tests or, where there are
/// none, by which is there.
pub(in crate::spl) open spec fn picks_by(vals: Seq<Val>, tests: Seq<Predicate>, r: Val) -> bool {
    &&& plainly(r.term.formal())
    &&& tests.len() > 0 ==> forall|w: World, at: Scope, a: Seq<Meant>, so: Seq<bool>|
        #![trigger told_vals(vals, w, at, a), all_true(w, tests, at, so)]
        told_vals(vals, w, at, a) && all_true(w, tests, at, so) ==> worth(
            w,
            r.term,
            at,
            as_known(r.kind, pick(so, a).v),
        )
    &&& tests.len() == 0 ==> forall|w: World, at: Scope, a: Seq<Meant>| #[trigger]
        told_vals(vals, w, at, a) ==> worth(w, r.term, at, as_known(r.kind, pick(there_of(a), a).v))
}

/// What the arguments of a call give, by their places.
#[verifier::spinoff_prover]
proof fn lemma_choice_row(
    me: Lowering,
    table: Table,
    of: Expr,
    parts: (Seq<char>, Seq<Expr>),
    vals: Seq<Val>,
    tests: Seq<Predicate>,
    on: On,
    w: World,
    at: Scope,
)
    requires
        calls_it(of, parts.0, parts.1),
        chooses(parts.0, parts.1.len()),
        told_covered(table.layout(me.elements()), of),
        vals.len() == vals_of(parts.0, parts.1).len(),
        forall|i: int|
            0 <= i < vals.len() ==> value_said(
                me,
                table,
                vals_of(parts.0, parts.1)[i],
                #[trigger] vals[i],
            ),
        tests.len() == asks_of(parts.0, parts.1).len(),
        forall|i: int|
            0 <= i < tests.len() ==> asked_so(
                me,
                table,
                asks_of(parts.0, parts.1)[i],
                parts.0 != "validate"@,
                #[trigger] tests[i],
            ),
        asked(me, table, on, w, at),
        told_reach(on, of),
    ensures
        ({
            let made = parts.1.map_values(|e: Expr| told_made(on, e));
            let a = vals_of(parts.0, made);
            &&& told_vals(vals, w, at, a)
            &&& forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i].ty is Bool)
            &&& !first_of(parts.0) ==> all_true(w, tests, at, so_of(parts.0, made))
        }),
{
    let (name, args) = parts;
    letters!["if" "case" "validate" "coalesce" "ifnull"];
    let cols = table.layout(me.elements());
    let made = args.map_values(|e: Expr| told_made(on, e));
    let a = vals_of(name, made);
    assert forall|i: int| 0 <= i < vals.len() implies told_val(#[trigger] vals[i], w, at, a[i])
        && !(a[i].ty is Bool) by {
        let k = if name == "if"@ {
            i + 1
        } else if by_pairs(name) {
            2 * i + 1
        } else {
            i
        };
        assert(vals_of(name, args)[i] == args[k] && a[i] == made[k]);
        lemma_argument_taken(cols, of, name, args, k);
        lemma_reach_part(on, of, k);
        assert(value_said(me, table, args[k], vals[i]));
    }
    assert(a.len() == vals.len());
    assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] a[i].ty is Bool) by {
        assert(told_val(vals[i], w, at, a[i]));
    }
    if !first_of(name) {
        let so = so_of(name, made);
        assert(so.len() == tests.len());
        assert forall|i: int| 0 <= i < tests.len() implies true_when(
            w,
            #[trigger] tests[i],
            at,
            so[i],
        ) by {
            let k = 2 * i;
            assert(asks_of(name, args)[i] == args[k]);
            lemma_argument_taken(cols, of, name, args, k);
            lemma_reach_part(on, of, k);
            lemma_truth_is(on, args[k]);
            assert(made[k] == told_made(on, args[k]));
            assert(asked_so(me, table, args[k], name != "validate"@, tests[i]));
            assert(so[i] == (holds(made[k]) == (name != "validate"@)));
        }
    }
}

/// A call that chooses, as the value that picks as it does.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_choice_said(
    me: Lowering,
    table: Table,
    of: Expr,
    parts: (Seq<char>, Seq<Expr>),
    vals: Seq<Val>,
    tests: Seq<Predicate>,
    r: Val,
)
    requires
        calls_it(of, parts.0, parts.1),
        chooses(parts.0, parts.1.len()),
        vals.len() == vals_of(parts.0, parts.1).len(),
        forall|i: int|
            0 <= i < vals.len() ==> value_said(
                me,
                table,
                vals_of(parts.0, parts.1)[i],
                #[trigger] vals[i],
            ),
        tests.len() == asks_of(parts.0, parts.1).len(),
        forall|i: int|
            0 <= i < tests.len() ==> asked_so(
                me,
                table,
                asks_of(parts.0, parts.1)[i],
                parts.0 != "validate"@,
                #[trigger] tests[i],
            ),
        nulls_empty(vals),
        fixed_by(parts.0, vals, r),
        is_one_of(r.kind, r.list, r.types, vals),
        r.whole_of is None,
        picks_by(vals, tests, r),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(settled);
    hide(as_known);
    hide(pick);
    hide(is_one_of);
    hide(nulls_empty);
    let (name, args) = parts;
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        assert forall|i: int| #![trigger vals[i]] 0 <= i < vals.len() implies {
            let e = vals_of(name, args)[i];
            &&& vals[i].kind == told_known(cols, e).kind
            &&& vals[i].list == told_known(cols, e).list
            &&& vals[i].check.says() == told_type(e)
        } by {
            lemma_value_taken(cols, of, name, args, i);
            assert(value_said(me, table, vals_of(name, args)[i], vals[i]));
        }
        lemma_choice_fixed(cols, of, name, args, vals, r);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            let made = args.map_values(|e: Expr| told_made(on, e));
            let (a, so) = (vals_of(name, made), so_of(name, made));
            lemma_choice_row(me, table, of, parts, vals, tests, on, w, at);
            letters!["if" "case" "validate" "coalesce" "ifnull" "mvfilter" "mvmap"];
            lemma_call_is(on, of, name, args);
            lemma_chosen(on, name, made, args);
            lemma_settled_known(on.cols, of, vals, w, at, a, so);
            assert(known(on.cols, of).kind == r.kind) by {
                reveal(told_known);
            }
            assert(worth(w, r.term, at, as_known(r.kind, pick(so, a).v)));
            lemma_picked_held(vals, w, at, a, so, r);
            lemma_pick_type(so, a);
        }
    }
}

/// What is picked is no condition's where none of the values is.
proof fn lemma_pick_type(so: Seq<bool>, a: Seq<Meant>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i].ty is Bool),
    ensures
        !(pick(so, a).ty is Bool),
{
}

/// A call that is taken takes each value it may pick.
proof fn lemma_value_taken(cols: Layout, of: Expr, name: Seq<char>, args: Seq<Expr>, i: int)
    requires
        calls_it(of, name, args),
        chooses(name, args.len()),
        told_covered(cols, of),
        0 <= i < vals_of(name, args).len(),
    ensures
        told_covered(cols, vals_of(name, args)[i]),
{
    letters!["if" "case" "validate" "coalesce" "ifnull"];
    if name == "if"@ {
        lemma_argument_taken(cols, of, name, args, i + 1);
    } else if by_pairs(name) {
        lemma_argument_taken(cols, of, name, args, 2 * i + 1);
    } else {
        lemma_argument_taken(cols, of, name, args, i);
    }
}

// ---- `null()`, `true()` and `false()`
/// The calls without an argument that are proved.
pub(in crate::spl) open spec fn asks_none(name: Seq<char>) -> bool {
    name == "null"@ || name == "true"@ || name == "false"@
}

/// What the meaning says of them.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_bare_made(on: On, of: Expr, name: Seq<char>)
    requires
        calls_it(of, name, Seq::empty()),
        asks_none(name),
    ensures
        told_made(on, of) == if name == "null"@ {
            nothing()
        } else {
            decided(name == "true"@)
        },
{
    letters!["null" "true" "false" "if" "case" "validate" "coalesce" "ifnull" "nullif" "mvfilter"
        "mvmap"];
    lemma_call_is(on, of, name, Seq::empty());
}

/// What is known of them.
#[verifier::spinoff_prover]
proof fn lemma_bare_known(cols: Layout, of: Expr, name: Seq<char>)
    requires
        calls_it(of, name, Seq::empty()),
        asks_none(name),
    ensures
        name == "null"@ ==> told_known(cols, of) == column(Kind::Text, false) && told_type(
            of,
        ) is Null,
        told_condition(of) == (name != "null"@),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    letters!["null" "true" "false" "if" "case" "validate" "coalesce" "ifnull" "nullif" "mvfilter"
        "mvmap" "min" "max" "split" "mvzip"];
    reveal(told_known);
    reveal(told_type);
    reveal(told_condition);
}

/// `null()`, as nothing.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_null_said(me: Lowering, table: Table, of: Expr, r: Val)
    requires
        calls_it(of, "null"@, Seq::empty()),
        r.kind is Text && !r.list && r.check is Null && r.whole_of is None,
        plainly(r.term.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Missing),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let cols = table.layout(me.elements());
    lemma_bare_known(cols, of, "null"@);
    assert(listed(Value::Missing) == seq![Value::Missing]);
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
        r,
        w,
        at,
        told_made(on, of),
    ) && !(told_made(on, of).ty is Bool) by {
        lemma_bare_made(on, of, "null"@);
        assert(worth(w, r.term, at, Value::Missing));
    }
}

/// `true()` and `false()`, as what always or never holds.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_literal_said(
    me: Lowering,
    table: Table,
    of: Expr,
    so: bool,
    r: Predicate,
)
    requires
        calls_it(
            of,
            if so {
                "true"@
            } else {
                "false"@
            },
            Seq::empty(),
        ),
        forall|w: World, at: Scope| #[trigger] true_when(w, r, at, so),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    letters!["null" "true" "false"];
    let name = if so {
        "true"@
    } else {
        "false"@
    };
    lemma_bare_known(table.layout(me.elements()), of, name);
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
        w,
        r,
        at,
        told_truth(on, of),
    ) && told_made(on, of).ty is Bool by {
        lemma_bare_made(on, of, name);
        lemma_truth_is(on, of);
        assert(true_when(w, r, at, so));
    }
}

} // verus!
