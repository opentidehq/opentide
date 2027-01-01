//! What an operator asks of a type, and the constants it asks it with.
//!
//! What is proved: they are what [`meaning::how`](super::meaning),
//! [`meaning::constants`](super::meaning) and
//! [`meaning::as_written`](super::meaning) say. The patterns that a module does
//! not read as Falco does are written anew by `pattern`, which is trusted to.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Definitions;
use super::constant::{Read, read, typed};
#[cfg(verus_keep_ghost)]
use super::constant::{is_read, is_sized};
use super::field::Ty;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Bytes, Constants, How, bytes_in, constants, glob_regex, how, is_complete, is_globbed,
    is_root, needs_a_regex, odd_escape, posix_regex, two_globbed, under_regex,
};
use super::number::letters;
use super::operator::Sign;
use super::pattern;
use super::stand::Asks;
#[cfg(verus_keep_ghost)]
use super::stand::{case_in, op_in, test_in};
#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::As;

/// What an operator comes to with its texts.
#[verus_verify]
pub(super) enum Made {
    /// Falco refuses it.
    Refused,
    /// It is not said in a module.
    Beyond,
    /// Every value of the field meets it: it asks only that there is one.
    Always,
    Test(Asks, Vec<String>),
}

/// The constants of a comparison.
#[verus_verify]
pub(super) enum Values {
    Refused,
    TooGreat,
    /// The name of a list that nobody gave.
    AList(String),
    Are(Vec<Term>),
}

/// What writes a pattern as a module has it.
#[verus_verify]
#[derive(Clone, Copy)]
enum Writes {
    /// With `true`, for `iglob`.
    Glob(bool),
    Posix,
    Under,
}

verus! {

/// Whether that is how an operator compares.
pub open(super) spec fn is_how(of: How, r: Made) -> bool {
    match of {
        How::Refused => r is Refused,
        How::Beyond => r is Beyond,
        How::Always => r is Always,
        How::Test(op, case, texts) => r matches Made::Test(asks, it) && op == op_in(asks) && case
            == case_in(asks) && views(it@) == texts,
    }
}

/// Whether those are the constants.
pub open(super) spec fn are_read(w: World, at: Scope, of: Constants, r: Values) -> bool {
    match of {
        Constants::Refused => r is Refused,
        Constants::TooGreat => r is TooGreat,
        Constants::AList(name) => r matches Values::AList(it) && it@ == name,
        Constants::Are(vs) => r matches Values::Are(terms) && all_worth(w, terms@, at, vs),
    }
}

/// Whether some terms are worth these, where there are any.
pub open(super) spec fn are_typed(
    w: World,
    at: Scope,
    of: Option<Seq<Value>>,
    r: Option<Vec<Term>>,
) -> bool {
    match of {
        Some(vs) => r matches Some(terms) && all_worth(w, terms@, at, vs),
        None => r is None,
    }
}

/// The pattern something writes.
spec fn wrote(by: Writes, of: Text) -> Option<Text> {
    match by {
        Writes::Glob(folds) => glob_regex(of, folds),
        Writes::Posix => posix_regex(of),
        Writes::Under => under_regex(of),
    }
}

/// Whether a text that may not be there is that one.
spec fn is_text(r: Option<String>, of: Option<Text>) -> bool {
    match of {
        Some(of) => r matches Some(it) && it@ == of,
        None => r is None,
    }
}

} // verus!

#[verus_verify]
impl Writes {
    #[verus_spec(r =>
        ensures
            is_text(r, wrote(self, of@)),
    )]
    fn one(self, of: &str) -> Option<String> {
        match self {
            Self::Glob(folds) => pattern::of_glob(of, folds),
            Self::Posix => pattern::of_posix(of),
            Self::Under => pattern::under(of),
        }
    }

    /// Each of some patterns, where all of them can be written.
    #[verus_spec(r =>
        ensures
            match r {
                Some(it) => views(it@) == views(of@).map_values(|s: Text| wrote(self, s)->0) && forall|i: int| 0 <= i < of@.len() ==> wrote(self, #[trigger] views(of@)[i]) is Some,
                None => exists|i: int| 0 <= i < of@.len() && wrote(self, #[trigger] views(of@)[i]) is None,
            },
    )]
    fn each(self, of: &[String]) -> Option<Vec<String>> {
        let mut all: Vec<String> = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost to = |s: Text| wrote(self, s)->0; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                to == (|s: Text| wrote(self, s)->0),
                views(all@) =~= views(of@).take(i as int).map_values(to),
                forall|k: int| 0 <= k < i ==> wrote(self, #[trigger] views(of@)[k]) is Some,
            decreases of@.len() - i
        ))]
        while i < of.len() {
            proof! { assert(views(of@)[i as int] == of@[i as int]@); }
            proof_decl! { let ghost before = views(all@); }
            let made = self.one(&of[i])?;
            proof_decl! { let ghost one = made@; }
            all.push(made);
            proof! {
                assert(views(all@) =~= before.push(one));
                assert(views(of@).take(i + 1) =~= views(of@).take(i as int).push(of@[i as int]@));
            }
            i += 1;
        }
        proof! { assert(views(of@).take(of@.len() as int) =~= views(of@)); }
        Some(all)
    }
}

/// How an operator compares the values of a type with some texts.
#[verus_spec(r =>
    ensures
        is_how(how(sign, ty, views(texts@)), r),
)]
pub(super) fn made(sign: Sign, ty: Ty, texts: Vec<String>) -> Made {
    let asks = match sign {
        Sign::Eq | Sign::Ne | Sign::In | Sign::Intersects => {
            if matches!(ty, Ty::Network) {
                Asks::Cidr
            } else {
                Asks::Eq
            }
        }
        Sign::Lt => Asks::Lt,
        Sign::Le => Asks::Le,
        Sign::Gt => Asks::Gt,
        Sign::Ge => Asks::Ge,
        Sign::Contains(folds) => Asks::Contains(folds),
        Sign::Starts => Asks::Prefix,
        Sign::Ends => Asks::Suffix,
        Sign::HexContains => return unhexed(Asks::Contains(false), &texts),
        Sign::HexStarts => return unhexed(Asks::Prefix, &texts),
        Sign::Glob(folds) => {
            if any_needs_a_regex(&texts) {
                return match Writes::Glob(folds).each(&texts) {
                    Some(made) => {
                        proof! { assert(views(made@) =~= how(sign, ty, views(texts@))->Test_2); }
                        Made::Test(Asks::Whole(folds), made)
                    }
                    None => Made::Beyond,
                };
            }
            Asks::Glob(folds)
        }
        // `^` and `$` also match at line breaks in POSIX mode.
        Sign::Regex => {
            return match Writes::Posix.each(&texts) {
                Some(made) => {
                    proof! { assert(views(made@) =~= how(sign, ty, views(texts@))->Test_2); }
                    Made::Test(Asks::Lines, made)
                }
                None => Made::Refused,
            };
        }
        Sign::Under => {
            // A prefix with no component is over every path.
            if any_root(&texts) {
                return Made::Always;
            }
            // Which paths two globs find is not said.
            if has_two_globs(&texts) {
                return Made::Beyond;
            }
            return match Writes::Under.each(&texts) {
                Some(made) => {
                    proof! { assert(views(made@) =~= how(sign, ty, views(texts@))->Test_2); }
                    Made::Test(Asks::Whole(false), made)
                }
                None => Made::Beyond,
            };
        }
    };
    Made::Test(asks, texts)
}

/// Whether one of some globs is read another way by a module.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < of@.len() && needs_a_regex(#[trigger] views(of@)[i]),
)]
fn any_needs_a_regex(of: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !needs_a_regex(#[trigger] views(of@)[k]),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        proof! { assert(views(of@)[i as int] == of@[i as int]@); }
        if pattern::beyond_glob(&of[i]) || has_odd_escape(&of[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a glob has a `\` that a module's globs and `fnmatch` read two ways.
#[verus_spec(r =>
    ensures
        r == odd_escape(glob@),
)]
fn has_odd_escape(glob: &str) -> bool {
    let all = letters(glob);
    let mut i = 0;
    proof! { assert(all@.skip(0) =~= all@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == glob@,
            i <= all@.len(),
            odd_escape(all@) == odd_escape(all@.skip(i as int)),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof! {
            assert(all@.skip(i as int)[0] == all@[i as int]);
            if i + 1 < all.len() {
                assert(all@.skip(i as int)[1] == all@[i + 1]);
            }
        }
        if all[i] != '\\' {
            proof! { assert(all@.skip(i as int).skip(1) =~= all@.skip(i + 1)); }
            i += 1;
        } else if i + 1 < all.len() && matches!(all[i + 1], '\\' | '*' | '?') {
            proof! { assert(all@.skip(i as int).skip(2) =~= all@.skip(i + 2)); }
            i += 2;
        } else {
            return true;
        }
    }
    false
}

/// Whether a path has a glob character.
#[verus_spec(r =>
    ensures
        r == is_globbed(path@),
)]
fn has_a_glob(path: &str) -> bool {
    let all = letters(path);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == path@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> !(#[trigger] all@[k] == '*' || all@[k] == '?' || all@[k] == '['),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if matches!(all[i], '*' | '?' | '[') {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether two of some paths have a glob.
#[verus_spec(r =>
    ensures
        r == two_globbed(views(of@)),
)]
fn has_two_globs(of: &[String]) -> bool {
    let mut one = false;
    let mut i = 0;
    proof_decl! { let ghost mut first = 0int; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            one ==> 0 <= first < i && is_globbed(views(of@)[first]),
            !one ==> forall|k: int| 0 <= k < i ==> !is_globbed(#[trigger] views(of@)[k]),
            forall|k: int, l: int| 0 <= k < l < i ==>
                !(is_globbed(#[trigger] views(of@)[k]) && is_globbed(#[trigger] views(of@)[l])),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        proof! { assert(views(of@)[i as int] == of@[i as int]@); }
        if has_a_glob(&of[i]) {
            if one {
                proof! { assert(is_globbed(views(of@)[first]) && is_globbed(views(of@)[i as int])); }
                return true;
            }
            one = true;
            proof! { first = i as int; }
        }
        i += 1;
    }
    false
}

/// Whether one of some paths has no component.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < of@.len() && is_root(#[trigger] views(of@)[i]),
)]
fn any_root(of: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !is_root(#[trigger] views(of@)[k]),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        proof! { assert(views(of@)[i as int] == of@[i as int]@); }
        if pattern::has_no_component(&of[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// A test with the texts whose bytes some digits are.
#[verus_spec(r =>
    ensures
        ({
            let of = views(digits@);
            if exists|i: int| 0 <= i < of.len() && bytes_in(#[trigger] of[i]) is Refused {
                r is Refused
            } else if exists|i: int| 0 <= i < of.len() && bytes_in(#[trigger] of[i]) is NoText {
                r is Beyond
            } else {
                r matches Made::Test(it, texts) && it == asks && views(texts@) == of.map_values(|s: Text| bytes_in(s)->Text_0)
            }
        }),
)]
fn unhexed(asks: Asks, digits: &[String]) -> Made {
    let mut all: Vec<String> = Vec::new();
    let mut beyond = false;
    let mut i = 0;
    proof_decl! { let ghost to = |s: Text| bytes_in(s)->Text_0; let ghost of = views(digits@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= digits@.len(),
            of == views(digits@),
            to == (|s: Text| bytes_in(s)->Text_0),
            !beyond ==> views(all@) =~= of.take(i as int).map_values(to),
            forall|k: int| 0 <= k < i ==> !(bytes_in(#[trigger] of[k]) is Refused),
            beyond == exists|k: int| 0 <= k < i && bytes_in(#[trigger] of[k]) is NoText,
        decreases digits@.len() - i
    ))]
    while i < digits.len() {
        proof! { assert(of[i as int] == digits@[i as int]@); }
        proof_decl! { let ghost before = views(all@); }
        match pattern::unhexed(&digits[i]) {
            pattern::Unhexed::Refused => return Made::Refused,
            pattern::Unhexed::NoText => beyond = true,
            pattern::Unhexed::Text(text) => {
                proof_decl! { let ghost one = text@; }
                all.push(text);
                proof! { assert(views(all@) =~= before.push(one)); }
            }
        }
        proof! { assert(of.take(i + 1) =~= of.take(i as int).push(of[i as int])); }
        i += 1;
    }
    if beyond {
        return Made::Beyond;
    }
    proof! { assert(of.take(of.len() as int) =~= of); }
    Made::Test(asks, all)
}

/// The constants of a comparison, read by the type of its field. `complete` says
/// that no list of the rule is missing.
#[verus_spec(r =>
    requires
        is_sized(ty),
    ensures
        forall|w: World, at: Scope, d: Definitions| is_complete(d) == complete ==>
            #[trigger] are_read(w, at, constants(w.env, d, ty, views(texts@)), r),
)]
pub(super) fn values(texts: &[String], ty: Ty, complete: bool) -> Values {
    let mut all: Vec<Term> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost of = views(texts@); }
    proof! { assert(of.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            is_sized(ty),
            of == views(texts@),
            forall|w: World, at: Scope, d: Definitions| is_complete(d) == complete ==>
                #[trigger] are_read(w, at, constants(w.env, d, ty, of.take(i as int)), Values::Are(all)),
        decreases texts@.len() - i
    ))]
    while i < texts.len() {
        proof_decl! { let ghost before = all; let ghost n = i as int; }
        proof! { assert(of[n] == texts@[n]@); }
        let one = read(&texts[i], ty, complete);
        proof_decl! { let ghost said = one; }
        let stopped = match one {
            Read::Of(term) => {
                all.push(term);
                None
            }
            Read::Refused => Some(Values::Refused),
            Read::TooGreat => Some(Values::TooGreat),
            Read::AList => Some(Values::AList(texts[i].clone())),
        };
        proof! {
            let now = if stopped is Some { stopped->0 } else { Values::Are(all) };
            assert forall|w: World, at: Scope, d: Definitions| is_complete(d) == complete implies
                #[trigger] are_read(w, at, constants(w.env, d, ty, of.take(n + 1)), now) by {
                lemma_one_more(w, at, d, ty, of, n, before, said, now);
            }
        }
        if let Some(stop) = stopped {
            proof! {
                assert forall|w: World, at: Scope, d: Definitions| is_complete(d) == complete implies
                    #[trigger] are_read(w, at, constants(w.env, d, ty, of), stop) by {
                    assert(are_read(w, at, constants(w.env, d, ty, of.take(n + 1)), stop));
                    lemma_stopped(w.env, d, ty, of, n + 1);
                }
            }
            return stop;
        }
        i += 1;
    }
    proof! { assert(of.take(of.len() as int) =~= of); }
    Values::Are(all)
}

/// Every one of some texts read as a type, where each can be.
#[verus_spec(r =>
    requires
        is_sized(ty),
    ensures
        forall|w: World, at: Scope| #[trigger] are_typed(w, at, meaning::all_typed(w.env, ty, views(texts@)), r),
)]
fn all_typed(texts: &[String], ty: Ty) -> Option<Vec<Term>> {
    let mut all: Vec<Term> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost of = views(texts@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts@.len(),
            is_sized(ty),
            of == views(texts@),
            all@.len() == i,
            forall|w: World, at: Scope, k: int| 0 <= k < i ==>
                #[trigger] is_read(w, at, meaning::typed(w.env, ty, of[k]), Read::Of(all@[k])),
        decreases texts@.len() - i
    ))]
    while i < texts.len() {
        proof_decl! { let ghost before = all@; let ghost n = i as int; }
        proof! { assert(of[n] == texts@[n]@); }
        let one = typed(&texts[i], ty);
        proof_decl! { let ghost said = one; }
        let Read::Of(term) = one else {
            proof! {
                assert forall|w: World, at: Scope| #[trigger] are_typed(w, at, meaning::all_typed(w.env, ty, of), None) by {
                    assert(is_read(w, at, meaning::typed(w.env, ty, of[n]), said));
                }
            }
            return None;
        };
        all.push(term);
        proof! {
            assert forall|w: World, at: Scope, k: int| 0 <= k < i + 1 implies
                #[trigger] is_read(w, at, meaning::typed(w.env, ty, of[k]), Read::Of(all@[k])) by {
                if k < n {
                    assert(all@[k] == before[k]);
                    assert(is_read(w, at, meaning::typed(w.env, ty, of[k]), Read::Of(before[k])));
                } else {
                    assert(is_read(w, at, meaning::typed(w.env, ty, of[n]), said));
                }
            }
        }
        i += 1;
    }
    proof! {
        assert forall|w: World, at: Scope| #[trigger] are_typed(w, at, meaning::all_typed(w.env, ty, of), Some(all)) by {
            assert forall|k: int| 0 <= k < of.len() implies meaning::typed(w.env, ty, #[trigger] of[k]) is Is && worth(w, all@[k], at, meaning::typed(w.env, ty, of[k])->Is_0) by {
                assert(is_read(w, at, meaning::typed(w.env, ty, of[k]), Read::Of(all@[k])));
            }
        }
    }
    Some(all)
}

/// A test on a field of no known type and its constants, read as the type that
/// all of these are written as; `None` where they are texts.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, to: Option<As>| #[trigger] is_written(w, at, meaning::as_written(w.env, test_in(asks, to), views(texts@)), r),
)]
pub(super) fn as_written(asks: Asks, texts: &[String]) -> Option<(Asks, Option<As>, Vec<Term>)> {
    proof_decl! { let ghost of = views(texts@); }
    let ordered = matches!(asks, Asks::Lt | Asks::Le | Asks::Gt | Asks::Ge);
    if texts.is_empty() || !(ordered || matches!(asks, Asks::Eq)) {
        return None;
    }
    let long = Ty::Number {
        signed: true,
        bits: 64,
    };
    proof! { assert(long == meaning::long()); }
    if let Some(terms) = all_typed(texts, long) {
        proof! {
            assert forall|w: World, at: Scope, to: Option<As>| #[trigger] is_written(w, at, meaning::as_written(w.env, test_in(asks, to), of), Some((asks, Some(As::Number), terms))) by {
                    assert(are_typed(w, at, meaning::all_typed(w.env, long, of), Some(terms)));
            }
        }
        return Some((asks, Some(As::Number), terms));
    }
    if ordered {
        proof! {
            assert forall|w: World, at: Scope, to: Option<As>| #[trigger] is_written(w, at, meaning::as_written(w.env, test_in(asks, to), of), None) by {
                    assert(are_typed(w, at, meaning::all_typed(w.env, long, of), None));
            }
        }
        return None;
    }
    if let Some(terms) = all_typed(texts, Ty::Bool) {
        proof! {
            assert forall|w: World, at: Scope, to: Option<As>| #[trigger] is_written(w, at, meaning::as_written(w.env, test_in(asks, to), of), Some((asks, Some(As::Bool), terms))) by {
                    assert(are_typed(w, at, meaning::all_typed(w.env, long, of), None));
                    assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Bool, of), Some(terms)));
            }
        }
        return Some((asks, Some(As::Bool), terms));
    }
    if let Some(terms) = all_typed(texts, Ty::Address) {
        proof! {
            assert forall|w: World, at: Scope, to: Option<As>| #[trigger] is_written(w, at, meaning::as_written(w.env, test_in(asks, to), of), Some((asks, Some(As::Ip), terms))) by {
                    assert(are_typed(w, at, meaning::all_typed(w.env, long, of), None));
                    assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Bool, of), None));
                    assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Address, of), Some(terms)));
            }
        }
        return Some((asks, Some(As::Ip), terms));
    }
    if let Some(terms) = all_typed(texts, Ty::Network) {
        proof! {
            assert forall|w: World, at: Scope, to: Option<As>| #[trigger] is_written(w, at, meaning::as_written(w.env, test_in(asks, to), of), Some((Asks::Cidr, None, terms))) by {
                    assert(are_typed(w, at, meaning::all_typed(w.env, long, of), None));
                    assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Bool, of), None));
                    assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Address, of), None));
                    assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Network, of), Some(terms)));
            }
        }
        return Some((Asks::Cidr, None, terms));
    }
    proof! {
        assert forall|w: World, at: Scope, to: Option<As>| #[trigger] is_written(w, at, meaning::as_written(w.env, test_in(asks, to), of), None) by {
                assert(are_typed(w, at, meaning::all_typed(w.env, long, of), None));
                assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Bool, of), None));
                assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Address, of), None));
                assert(are_typed(w, at, meaning::all_typed(w.env, Ty::Network, of), None));
        }
    }
    None
}

verus! {

/// Whether that is the test and the constants, as they are written.
pub open(super) spec fn is_written(
    w: World,
    at: Scope,
    of: Option<(meaning::Test, Seq<Value>)>,
    r: Option<(Asks, Option<As>, Vec<Term>)>,
) -> bool {
    match of {
        Some((t, vs)) => r matches Some((asks, to, terms)) && t == test_in(asks, to) && all_worth(
            w,
            terms@,
            at,
            vs,
        ),
        None => r is None,
    }
}

/// One constant more.
proof fn lemma_one_more(
    w: World,
    at: Scope,
    d: Definitions,
    ty: Ty,
    of: Seq<Text>,
    n: int,
    before: Vec<Term>,
    said: Read,
    r: Values,
)
    requires
        0 <= n < of.len(),
        are_read(w, at, constants(w.env, d, ty, of.take(n)), Values::Are(before)),
        is_read(w, at, meaning::reading(w.env, d, ty, of[n]), said),
        match said {
            Read::Of(term) => r matches Values::Are(all) && all@ == before@.push(term),
            Read::Refused => r is Refused,
            Read::TooGreat => r is TooGreat,
            Read::AList => r matches Values::AList(name) && name@ == of[n],
        },
    ensures
        are_read(w, at, constants(w.env, d, ty, of.take(n + 1)), r),
{
    assert(of.take(n + 1).drop_last() =~= of.take(n));
    assert(of.take(n + 1).last() == of[n]);
}

/// What the first of some constants decide, all of them do.
proof fn lemma_stopped(
    e: opentide_semantics::env::Env,
    d: Definitions,
    ty: Ty,
    of: Seq<Text>,
    n: int,
)
    requires
        0 <= n <= of.len(),
        !(constants(e, d, ty, of.take(n)) is Are),
    ensures
        constants(e, d, ty, of) == constants(e, d, ty, of.take(n)),
    decreases of.len() - n,
{
    if n < of.len() {
        assert(of.take(n + 1).drop_last() =~= of.take(n));
        lemma_stopped(e, d, ty, of, n + 1);
    } else {
        assert(of.take(n) =~= of);
    }
}

} // verus!
