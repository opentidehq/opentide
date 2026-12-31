//! What a call of `replace` gives when its argument is what the meaning says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_call_is, lemma_held_settled};
#[cfg(verus_keep_ghost)]
use super::reach::case_held;
#[cfg(verus_keep_ghost)]
use super::swaps::{found_in, is_hit, swapped_in, template};
#[cfg(verus_keep_ghost)]
use super::{Meant, told_condition, told_known, told_made, told_type};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::beyond_ascii_case;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::texts::{put, read_anew, replaced, rewritten, taken};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{self, items, made_text, text_given, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::plain as as_splunk_has;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, call_type, column, function_column, known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{call_made, chosen, settled};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, can_hold};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind};
#[cfg(verus_keep_ghost)]
use crate::texts::groups::{lemma_match_groups, lemma_match_of_nothing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::rewritten as module_rewritten;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match, read_pattern};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- The calls that are proved
/// A character that a pattern may match nothing by: one without any takes each of its
/// characters.
pub(in crate::spl) open spec fn may_take_none(c: char) -> bool {
    c == '*' || c == '?' || c == '|' || c == '^' || c == '$' || c == '{' || c == '('
}

/// Whether a pattern is only characters and classes, so that it takes one at least. `\z`
/// takes none.
pub(in crate::spl) open spec fn takes_one(pattern: Text) -> bool {
    &&& pattern.len() > 0
    &&& forall|i: int| 0 <= i < pattern.len() ==> !may_take_none(#[trigger] pattern[i])
    &&& forall|i: int|
        0 < i < pattern.len() ==> !(pattern[i - 1] == '\\' && ((#[trigger] pattern[i]) == 'z'
            || pattern[i] == 'Z'))
}

/// Whether Splunk replaces each match that the module finds: no text has an empty one at its
/// end, close behind another, which Splunk no longer looks for (`x*` in abc). A pattern that
/// takes a character is one, and so is `^a*`. `$` is none: it is found before a last line feed
/// and again behind it.
#[verifier::opaque]
pub(in crate::spl) open spec fn takes_each(pattern: Text) -> bool {
    &&& forall|s: Text|
        s.len() > 0 ==> (#[trigger] found_in(pattern, s) matches Some(found) ==> taken(
            found,
            s.len(),
        ) == found)
    &&& takes_one(pattern) ==> forall|s: Text|
        s.len() == 0 ==> (#[trigger] found_in(pattern, s) matches Some(found) ==> found.len() == 0)
}

/// A pattern whose every match takes a character is one of these.
pub(in crate::spl) proof fn lemma_takes_each(pattern: Text)
    requires
        forall|s: Text, i: int|
            #![trigger found_in(pattern, s)->0[i]]
            found_in(pattern, s) is Some && 0 <= i < found_in(pattern, s)->0.len() ==> found_in(
                pattern,
                s,
            )->0[i].start < s.len(),
    ensures
        takes_each(pattern),
{
    reveal(takes_each);
    assert forall|s: Text| s.len() == 0 implies (#[trigger] found_in(pattern, s) matches Some(found)
        ==> found.len() == 0) by {
        if let Some(found) = found_in(pattern, s) {
            if found.len() > 0 {
                assert(found_in(pattern, s)->0[0].start < s.len());
            }
        }
    }
    assert forall|s: Text| s.len() > 0 implies (#[trigger] found_in(pattern, s) matches Some(found)
        ==> taken(found, s.len()) == found) by {
        if let Some(found) = found_in(pattern, s) {
            if found.len() > 0 {
                assert(found_in(pattern, s)->0[found.len() - 1].start < s.len());
            }
        }
    }
}

/// The calls of `replace` that are proved: with a pattern and a replacement that are written.
/// The meaning says nothing of a pattern that Splunk reads anew behind each match
/// (`read_anew`), and of another only what is put for an empty match at the end is asked.
pub(in crate::spl) open spec fn is_replace(name: Text, args: Seq<Expr>) -> bool {
    &&& name == "replace"@
    &&& args.len() == 3
    &&& args[1].says matches Says::Text(p) && !read_anew(p@) && (args[2].says matches Says::Text(q)
        && (q@.len() == 0 || takes_each(p@)))
}

/// What is said of a pattern, a replacement and what the module puts for it.
pub(super) open spec fn puts(pattern: Text, new: Text, core: Text, guarded: bool) -> bool {
    &&& read_pattern(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, Asks::Groups) matches Some(
        of,
    ) && core == template(new, of.groups)
    &&& !guarded ==> new.len() == 0 || takes_one(pattern)
}

// ---- The two rewritings
/// The module's text with each match replaced is Splunk's.
proof fn lemma_same_rewritten(s: Text, found: Seq<Match>, new: Text, groups: nat, at: nat)
    requires
        forall|i: int| 0 <= i < found.len() ==> (#[trigger] found[i]).groups.len() == groups + 1,
    ensures
        module_rewritten(s, found, template(new, groups), at, false) == rewritten(
            s,
            found,
            new,
            at,
        ),
    decreases found.len(),
{
    if found.len() > 0 && at <= found[0].start <= found[0].end <= s.len() {
        super::swaps::lemma_template(new, groups, found[0]);
        let rest = found.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).groups.len()
            == groups + 1 by {
            assert(rest[i] == found[i + 1]);
        }
        lemma_same_rewritten(s, rest, new, groups, found[0].end);
    }
}

/// Where nothing is put, an empty match at the end changes nothing.
proof fn lemma_without_last(s: Text, found: Seq<Match>, at: nat)
    requires
        found.len() > 0,
        found.last().start == s.len(),
        at <= s.len(),
    ensures
        rewritten(s, found.drop_last(), Seq::empty(), at) == rewritten(s, found, Seq::empty(), at),
    decreases found.len(),
{
    let before = found.drop_last();
    if found.len() == 1 {
        assert(found[0] == found.last());
        if found[0].end == s.len() {
            assert(found.skip(1) =~= Seq::empty());
            assert(put(Seq::empty(), found[0]) =~= Seq::empty());
            assert(rewritten(s, found.skip(1), Seq::empty(), found[0].end) =~= Seq::empty());
            assert(s.subrange(at as int, s.len() as int) + Seq::<char>::empty() + Seq::<
                char,
            >::empty() =~= s.skip(at as int));
        }
    } else {
        assert(before[0] == found[0]);
        if at <= found[0].start <= found[0].end <= s.len() {
            assert(before.skip(1) =~= found.skip(1).drop_last());
            assert(found.skip(1).last() == found.last());
            lemma_without_last(s, found.skip(1), found[0].end);
        }
    }
}

/// An empty text stays one where nothing is put.
proof fn lemma_empty_stays(s: Text, found: Seq<Match>, at: nat)
    requires
        s.len() == 0,
    ensures
        rewritten(s, found, Seq::empty(), at).len() == 0,
    decreases found.len(),
{
    if found.len() > 0 && at <= found[0].start <= found[0].end <= s.len() {
        lemma_empty_stays(s, found.skip(1), found[0].end);
        assert(put(Seq::empty(), found[0]).len() == 0);
    }
}

/// Of an empty text no match is taken.
proof fn lemma_none_taken(pattern: Text, s: Text)
    requires
        s.len() == 0,
        found_in(pattern, s) is Some,
    ensures
        taken(found_in(pattern, s)->0, s.len()).len() == 0,
{
    lemma_match_of_nothing(Dialect::Pcre, pattern, Case::Exact, Asks::Groups, s);
}

/// Of another some are where some are found.
proof fn lemma_some_taken(found: Seq<Match>, len: nat)
    requires
        len > 0,
    ensures
        taken(found, len).len() == 0 <==> found.len() == 0,
        taken(found, len) == found || taken(found, len) == found.drop_last() && found.len() > 0
            && found.last().start == len,
{
}

/// A text with each match that is taken replaced, as the meaning has it: itself where none is.
pub(super) open spec fn text_replaced(s: Text, pattern: Text, new: Text) -> Text {
    let all = taken(found_in(pattern, s)->0, s.len());
    if all.len() == 0 {
        s
    } else {
        rewritten(s, all, new, 0)
    }
}

/// What the module gives, but for an empty text where that is kept, is that text.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_text_replaced(
    s: Text,
    pattern: Text,
    new: Text,
    core: Text,
    guarded: bool,
)
    requires
        puts(pattern, new, core, guarded),
        new.len() == 0 || takes_each(pattern),
    ensures
        found_in(pattern, s) is Some,
        !(guarded && s.len() == 0) ==> swapped_in(Value::Str(s), pattern, core) == Value::Str(
            text_replaced(s, pattern, new),
        ),
        s.len() == 0 ==> text_replaced(s, pattern, new) == s,
        taken(found_in(pattern, s)->0, s.len()).len() > 0 ==> found_in(pattern, s)->0.len() > 0,
        s.len() > 0 && found_in(pattern, s)->0.len() > 0 ==> taken(
            found_in(pattern, s)->0,
            s.len(),
        ).len() > 0,
{
    reveal(takes_each);
    lemma_match_groups(Dialect::Pcre, pattern, Case::Exact, Asks::Groups, s);
    let groups = read_pattern(
        Dialect::Pcre,
        pattern,
        Seq::empty(),
        Case::Exact,
        Asks::Groups,
    )->0.groups;
    let found = found_in(pattern, s)->0;
    lemma_same_rewritten(s, found, new, groups, 0);
    if s.len() == 0 {
        lemma_none_taken(pattern, s);
        if new.len() == 0 {
            assert(new =~= Seq::empty());
            lemma_empty_stays(s, found, 0);
            assert(rewritten(s, found, new, 0) =~= s);
        } else if !guarded {
            assert(found.len() == 0);
            assert(s.skip(0) =~= s);
        }
    } else {
        lemma_some_taken(found, s.len());
        if found.len() == 0 {
            assert(s.skip(0) =~= s);
        } else if taken(found, s.len()) != found {
            assert(new =~= Seq::empty());
            lemma_without_last(s, found, 0);
        }
    }
}

// ---- What the meaning calls
/// It chooses nothing, and is none of the functions that the meaning tells by themselves.
#[verifier::spinoff_prover]
proof fn lemma_no_other(args: Seq<Meant>)
    ensures
        chosen("replace"@, args) is None,
        calls::texts::is_one("replace"@),
        "replace"@ != "mvfilter"@,
        "replace"@ != "mvmap"@,
        "replace"@ != "split"@,
        "replace"@ != "if"@,
        "replace"@ != "case"@,
        "replace"@ != "validate"@,
        "replace"@ != "coalesce"@,
        "replace"@ != "ifnull"@,
        "replace"@ != "nullif"@,
        "replace"@ != "null"@,
{
    letters!["isnull" "isnotnull" "if" "case" "validate" "coalesce" "ifnull" "nullif" "null" "true"
        "false" "replace" "mvfilter" "mvmap" "split"];
}

/// What the meaning gives of a call of it.
#[verifier::spinoff_prover]
proof fn lemma_given(on: On, args: Seq<Meant>, written: Seq<Expr>, p: Text, q: Text)
    requires
        args.len() == 3,
        written.len() == 3,
        written[1].says matches Says::Text(t) && t@ == p,
        written[2].says matches Says::Text(t) && t@ == q,
        replaced(args[0], p, q) is Some,
    ensures
        call_made(on, "replace"@, args, written) == replaced(args[0], p, q)->0,
{
    hide(calls::texts::length_of);
    hide(calls::texts::cased);
    hide(calls::texts::digest);
    hide(calls::texts::trimmed);
    hide(calls::texts::substring);
    hide(calls::texts::as_string);
    hide(calls::texts::url_decoded);
    hide(replaced);
    hide(chosen);
    lemma_no_other(args);
    reveal(calls::given);
    letters!["len" "length" "lower" "ltrim" "md5" "rtrim" "sha1" "sha256" "sha512" "substr"
        "tostring" "trim" "upper" "urldecode" "replace"];
}

/// What is known of it before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_column(args: Seq<Expr>)
    requires
        args.len() == 3,
        args[1].says is Text,
        args[2].says is Text,
    ensures
        forall|columns: Seq<Column>, types: Seq<Checked>|
            columns.len() == args.len() ==> #[trigger] function_column(
                "replace"@,
                columns,
                types,
                args,
            ) == column(
                if columns[0].kind is Str {
                    Kind::Str
                } else {
                    Kind::Text
                },
                false,
            ),
{
    hide(crate::spl::meaning::values::typing::picked);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "len" "length" "mvcount" "tonumber" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "round"
        "log" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512" "tostring" "urldecode"
        "substr" "strftime" "replace" "in"];
}

/// The type that Splunk's check finds of it.
#[verifier::spinoff_prover]
proof fn lemma_type()
    ensures
        forall|types: Seq<Checked>| #[trigger] call_type("replace"@, types) == Checked::Str,
{
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "replace" "in"];
}

/// What is known of a call of it, from the search alone.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_replace_known(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "replace"@, args),
        args.len() == 3,
        args[1].says is Text,
        args[2].says is Text,
    ensures
        told_known(cols, of) == column(
            if told_known(cols, args[0]).kind is Str {
                Kind::Str
            } else {
                Kind::Text
            },
            false,
        ),
{
    hide(function_column);
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    lemma_no_other(Seq::empty());
    lemma_column(args);
    reveal(told_known);
}

/// And its type.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_replace_checked(of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "replace"@, args),
        args.len() == 3,
    ensures
        told_type(of) == Checked::Str,
        !told_condition(of),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(call_type);
    lemma_no_other(Seq::empty());
    lemma_type();
    reveal(told_type);
    reveal(told_condition);
}

/// What `replace` gives of a value that has a text, and of another.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_replaced(a: Meant, p: Text, q: Text)
    requires
        !read_anew(p),
        text_given(a) matches Some(s) ==> !beyond_ascii_case(p, s) && found_in(p, s) is Some,
    ensures
        replaced(a, p, q) is Some,
        text_given(a) is None ==> replaced(a, p, q)->0 == calls::nothing(
            crate::spl::meaning::values::Ty::Str,
        ),
        text_given(a) matches Some(s) ==> replaced(a, p, q)->0 == if taken(
            found_in(p, s)->0,
            s.len(),
        ).len() == 0 {
            Meant { v: as_splunk_has(a.v), ty: a.ty }
        } else {
            made_text(text_replaced(s, p, q))
        },
{
    hide(read_anew);
    hide(beyond_ascii_case);
    hide(taken);
    hide(rewritten);
}

/// The letters that a row's text has beside a pattern that asks for any letter case.
pub(super) proof fn lemma_case_of_text(a: Meant, second: Expr, p: Text, s: Text)
    requires
        case_held(a, second),
        second.says matches Says::Text(t) && t@ == p,
        text_given(a) == Some(s),
        one(a.v) == a.v,
    ensures
        !beyond_ascii_case(p, s),
{
    hide(beyond_ascii_case);
    assert(items(a) =~= seq![a.v]);
    assert(text_in(items(a)[0]) == s);
}

/// What the meaning says of a call of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_replace_made(on: On, of: Expr, args: Seq<Expr>, p: Text, q: Text)
    requires
        calls_it(of, "replace"@, args),
        args.len() == 3,
        args[1].says matches Says::Text(t) && t@ == p,
        args[2].says matches Says::Text(t) && t@ == q,
        replaced(told_made(on, args[0]), p, q) is Some,
        can_hold(
            column(told_known(on.cols, of).kind, false),
            replaced(told_made(on, args[0]), p, q)->0.v,
        ),
    ensures
        told_made(on, of) == replaced(told_made(on, args[0]), p, q)->0,
{
    hide(replaced);
    hide(settled);
    let values = args.map_values(|e: Expr| told_made(on, e));
    assert(values[0] == told_made(on, args[0]));
    lemma_no_other(values);
    lemma_call_is(on, of, "replace"@, args);
    lemma_given(on, values, args, p, q);
    assert(told_known(on.cols, of) == known(on.cols, of)) by {
        reveal(told_known);
    }
    lemma_held_settled(on.cols, of, replaced(told_made(on, args[0]), p, q)->0, false);
}

} // verus!
