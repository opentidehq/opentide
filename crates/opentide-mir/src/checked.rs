//! A module that is well formed, with the JSON that writes it: what `at`,
//! `via`, `written` and `reason` say is in the JSON alone, for it has no
//! meaning.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{canonical, canonical_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::explained::explained;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, depth, is_plain, width};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::well_formed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, json_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::same_module::theorem_same_module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::still::lemma_canonical_still;
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::{self, legible, lemma_read_is_finite, lemma_reads_back};

use crate::canonical::in_canonical_form;
use crate::check::check;
#[cfg(verus_keep_ghost)]
use crate::check::named_once;
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{
    json, jsons, lemma_json, lemma_starts_within, members, sized, starts_at, within,
};
use crate::module::Module;
#[cfg(verus_keep_ghost)]
use crate::read::lemma_deepest;
use crate::read::{DEEPEST, Why, finite, read_text};
use crate::shape::{Problem, wrong};
#[cfg(verus_keep_ghost)]
use crate::view::module_of;
use crate::whole::{module, place_of};
use crate::write;
#[cfg(verus_keep_ghost)]
use crate::write::writable;

/// A well-formed module, with the JSON that writes it.
#[verus_verify]
#[derive(Debug)]
pub struct Checked {
    form: Json,
    module: Module,
}

verus! {

/// Whether a JSON value is the form of a well-formed module, says why each
/// open value and each bound is there, and nests no deeper than what is read.
#[verifier::opaque]
pub open spec fn is_form(j: formal::Json, m: means::Module) -> bool {
    &&& form::module_of(j) == Some(m)
    &&& well_formed(m)
    &&& explained(j)
    &&& depth(j) <= DEEPEST
}

/// What makes a value the form of one.
proof fn lemma_form(j: formal::Json, m: means::Module)
    requires
        form::module_of(j) == Some(m),
        well_formed(m),
        explained(j),
        depth(j) <= DEEPEST,
    ensures
        is_form(j, m),
{
    reveal(is_form);
}

/// And of none.
proof fn lemma_no_form(j: formal::Json, m: means::Module)
    requires
        form::module_of(j) == Some(m),
        !well_formed(m) || !explained(j),
    ensures
        forall|m: means::Module| !#[trigger] is_form(j, m),
{
    reveal(is_form);
}

/// Every form nests no deeper than what is read, and is plain.
proof fn lemma_forms()
    ensures
        forall|j: formal::Json, m: means::Module| #[trigger]
            is_form(j, m) ==> depth(j) <= DEEPEST && is_plain(j),
{
    reveal(is_form);
    assert forall|j: formal::Json, m: means::Module| #[trigger] is_form(j, m) implies depth(j)
        <= DEEPEST && is_plain(j) by {
        lemma_module_is_plain(j);
    }
}

/// A value that is no module's is the form of none.
proof fn lemma_no_module(j: formal::Json)
    ensures
        form::module_of(j) is None ==> forall|m: means::Module| !#[trigger] is_form(j, m),
{
    reveal(is_form);
}

impl Checked {
    /// The JSON is the module's, and can be written.
    #[verifier::type_invariant]
    spec fn is_right(self) -> bool {
        &&& is_form(json(self.form), module_of(self.module))
        &&& named_once(self.module)
        &&& writable(self.form)
    }

    /// The module, as the definition has it.
    pub closed spec fn view(self) -> means::Module {
        module_of(self.module)
    }

    /// Its JSON, as the definition has it.
    pub closed spec fn form(self) -> formal::Json {
        json(self.form)
    }
}

} // verus!

#[verus_verify]
impl Checked {
    /// The module that a JSON value is the form of.
    ///
    /// # Errors
    ///
    /// What is wrong, and where: at least one problem, each at the place of the
    /// value or of one that it holds. A value is refused only
    /// when it is the form of no well-formed module, when it nests deeper than
    /// [`DEEPEST`], or when it holds a number that no text writes: an infinity,
    /// say.
    #[verus_spec(r =>
        ensures
            match r {
                Ok(it) => it.form() == json(j) && is_form(it.form(), it@),
                Err(all) => all@.len() > 0 && (forall|i: int| 0 <= i < all@.len() ==> starts_at(j, (#[trigger] all@[i]).at))
                    && !(is_bounded(j, DEEPEST as nat)
                    && exists|m: means::Module| #[trigger] is_form(json(j), m)),
            },
    )]
    pub fn of(j: Json) -> Result<Self, Vec<Problem>> {
        proof! { lemma_forms(); }
        if let Err(problem) = bounded(&j, DEEPEST) {
            return Err(only(problem));
        }
        match made(&j) {
            Ok(it) => Ok(Self {
                form: j,
                module: it,
            }),
            Err(problem) => Err(only(placed(&j, problem))),
        }
    }

    /// The module itself.
    #[must_use]
    #[verus_spec(r =>
        ensures
            module_of(*r) == self@,
            named_once(*r),
            is_form(self.form(), self@),
    )]
    pub fn module(&self) -> &Module {
        proof! { use_type_invariant(self); }
        &self.module
    }

    /// The JSON that writes it.
    #[must_use]
    #[verus_spec(r =>
        ensures
            json(*r) == self.form(),
            is_form(self.form(), self@),
    )]
    pub fn json(&self) -> &Json {
        proof! { use_type_invariant(self); }
        &self.form
    }

    /// The text of its JSON, without white space: [`read`] gives the same
    /// module back.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@ == json_text(self.form()),
            read_json(r@) == Some(self.form()),
            is_form(self.form(), self@),
    )]
    pub fn write(&self) -> String {
        proof! {
            use_type_invariant(self);
            lemma_legible(json(self.form));
            lemma_reads_back(json(self.form));
        }
        let mut out = String::new();
        write::value(&mut out, &self.form);
        proof! { assert(out@ =~= json_text(json(self.form))); }
        out
    }

    /// The text of its canonical form, which means the same: two modules are
    /// the same when theirs are. It has no `reason`, so that of a module with an open value or a
    /// bound is not for [`read`].
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@ == canonical_text(self.form()),
            read_json(r@) == Some(canonical(self.form())),
            canonical(canonical(self.form())) == canonical(self.form()),
            form::module_of(canonical(self.form())) == Some(self@),
    )]
    pub fn canonical_text(&self) -> String {
        proof! {
            use_type_invariant(self);
            crate::shape::lemma_sound(self.form);
            lemma_canonical_still(json(self.form));
            reveal(is_form);
            theorem_same_module(json(self.form));
            lemma_legible(canonical(json(self.form)));
            lemma_reads_back(canonical(json(self.form)));
        }
        let form = in_canonical_form(&self.form);
        let mut out = String::new();
        write::value(&mut out, &form);
        proof! { assert(out@ =~= canonical_text(json(self.form))); }
        out
    }
}

/// The module that a JSON value is the form of; or what is wrong with it.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_bounded(*j, DEEPEST as nat),
    ensures
        match r {
            Ok(it) => is_form(json(*j), module_of(it)) && named_once(it) && is_plain(json(*j)),
            Err(_) => forall|m: means::Module| !#[trigger] is_form(json(*j), m),
        },
)]
fn made(j: &Json) -> Result<Module, Problem> {
    proof! { lemma_no_module(json(*j)); }
    let it = module(j)?;
    proof! {
        lemma_module_is_plain(json(*j));
        crate::shape::lemma_sound(*j);
    }
    if let Err(fault) = check(&it) {
        proof! { lemma_no_form(json(*j), module_of(it)); }
        let at = place_of(j, &fault.place);
        return Err(Problem {
            at,
            says: fault.says,
            name: fault.name,
        });
    }
    proof! {
        if !explained(json(*j)) {
            lemma_no_form(json(*j), module_of(it));
        }
    }
    crate::explained::explained(j)?;
    proof! { lemma_form(json(*j), module_of(it)); }
    Ok(it)
}

/// The module that a text writes: the JSON form of a well-formed one, which
/// nests no deeper than [`DEEPEST`].
///
/// # Errors
///
/// What is wrong, and where: at least one problem, each at a character of the
/// text, or at its end where more of it is expected.
#[verus_spec(r =>
    ensures
        match r {
            Ok(it) => read_json(text@) == Some(it.form()) && is_form(it.form(), it@),
            Err(all) => all@.len() > 0 && (forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).at <= text@.len())
                && !(read_json(text@) matches Some(j)
                && exists|m: means::Module| #[trigger] is_form(j, m)),
        },
)]
pub fn read(text: &str) -> Result<Checked, Vec<Problem>> {
    proof! {
        lemma_read_is_finite(text@);
        lemma_forms();
    }
    match read_text(text) {
        Ok(j) => {
            proof! {
                assert forall|at: usize| #[trigger] starts_at(j, at) implies at <= text@.len() by {
                    lemma_starts_within(j, at, text@.len());
                }
            }
            Checked::of(j)
        }
        Err(wrong) => Err(only(Problem {
            at: wrong.at,
            says: match wrong.why {
                Why::NoJson => "this is no JSON",
                Why::TooDeep => TOO_DEEP,
                Why::TooLarge => "this number is too large for a double",
            },
            name: None,
        })),
    }
}

/// What is said of a value past [`DEEPEST`].
#[verus_verify]
pub const TOO_DEEP: &str = "this nests deeper than 64 levels";

/// A problem, at the start of the whole when its place is that of no value in
/// it. The functions that read a part give the place of what they read, which
/// their contracts don't say.
#[verus_spec(r =>
    ensures
        starts_at(*j, r.at),
        starts_at(*j, problem.at) ==> r == problem,
)]
fn placed(j: &Json, problem: Problem) -> Problem {
    if is_place(j, problem.at) {
        problem
    } else {
        Problem {
            at: j.at,
            says: problem.says,
            name: problem.name,
        }
    }
}

verus! {

/// A value starts wherever one that it holds does.
proof fn lemma_holds_places(j: Json, i: int, at: usize)
    ensures
        j.kind matches Kind::List(of) ==> 0 <= i < of@.len() ==> {
            &&& decreases_to!(j => of@[i])
            &&& starts_at(of@[i], at) ==> starts_at(j, at)
        },
        j.kind matches Kind::Object(of) ==> 0 <= i < of@.len() ==> {
            &&& decreases_to!(j => of@[i].1)
            &&& starts_at(of@[i].1, at) ==> starts_at(j, at)
        },
{
}

} // verus!

/// Whether a value starts at this character, or one that it holds does.
#[verus_spec(r =>
    ensures
        r == starts_at(*j, at),
    decreases *j,
)]
fn is_place(j: &Json, at: usize) -> bool {
    if j.at == at {
        return true;
    }
    match &j.kind {
        Kind::List(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::List(*of),
                    forall|k: int| 0 <= k < i ==> !starts_at(#[trigger] of@[k], at),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! { lemma_holds_places(*j, i as int, at); }
                if is_place(&of[i], at) {
                    return true;
                }
                i += 1;
            }
            false
        }
        Kind::Object(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    j.kind == Kind::Object(*of),
                    forall|k: int| 0 <= k < i ==> !starts_at((#[trigger] of@[k]).1, at),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! { lemma_holds_places(*j, i as int, at); }
                if is_place(&of[i].1, at) {
                    return true;
                }
                i += 1;
            }
            false
        }
        _ => false,
    }
}

/// One problem, as a list.
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
#[verus_spec(r =>
    ensures
        r@ == seq![problem],
)]
fn only(problem: Problem) -> Vec<Problem> {
    let mut all = Vec::new();
    all.push(problem);
    all
}

verus! {

/// Whether a value nests no deeper than this, holds in 64 bits each number
/// that fits them, and has no `real` that is no number.
pub open spec fn is_bounded(j: Json, deep: nat) -> bool {
    sized(j) && form::is_finite(json(j)) && depth(json(j)) <= deep
}

/// So does one with each of its values one level less.
proof fn lemma_bounded(j: Json, deep: nat)
    ensures
        deep == 0 ==> !is_bounded(j, deep),
        deep > 0 ==> match j.kind {
            Kind::List(of) => is_bounded(j, deep) <==> forall|i: int|
                0 <= i < of@.len() ==> is_bounded(#[trigger] of@[i], (deep - 1) as nat),
            Kind::Object(of) => is_bounded(j, deep) <==> forall|i: int|
                0 <= i < of@.len() ==> is_bounded((#[trigger] of@[i]).1, (deep - 1) as nat),
            Kind::Real(bits) => is_bounded(j, deep) <==> opentide_semantics::number::is_finite(
                bits,
            ),
            Kind::Huge(..) => is_bounded(j, deep) ==> !is_plain(json(j)),
            _ => is_bounded(j, deep),
        },
{
    reveal(form::is_finite);
    reveal(is_plain);
    lemma_json(j);
    let f = json(j);
    let less = if deep > 0 {
        (deep - 1) as nat
    } else {
        0
    };
    lemma_deepest(f, width(f), less);
    match j.kind {
        Kind::List(of) => {
            let all = jsons(of@);
            assert forall|i: int| 0 <= i < of@.len() implies #[trigger] all[i] == json(of@[i]) by {}
            if deep > 0 && is_bounded(j, deep) {
                assert forall|i: int| 0 <= i < of@.len() implies is_bounded(
                    #[trigger] of@[i],
                    less,
                ) by {
                    assert(all[i] == json(of@[i]));
                }
            }
        },
        Kind::Object(of) => {
            let all = members(of@);
            assert forall|i: int| 0 <= i < of@.len() implies #[trigger] all[i] == (
                of@[i].0@,
                json(of@[i].1),
            ) by {}
            if deep > 0 && is_bounded(j, deep) {
                assert forall|i: int| 0 <= i < of@.len() implies is_bounded(
                    (#[trigger] of@[i]).1,
                    less,
                ) by {
                    assert(all[i] == (of@[i].0@, json(of@[i].1)));
                }
            }
        },
        _ => {},
    }
}

/// The form of a module is plain.
proof fn lemma_module_is_plain(j: formal::Json)
    ensures
        form::module_of(j) is Some ==> is_plain(j),
{
    reveal(form::module_of);
}

/// A finite value is legible: its doubles read back.
proof fn lemma_legible(j: formal::Json)
    requires
        form::is_finite(j),
    ensures
        legible(j),
    decreases j,
{
    reveal(form::is_finite);
    reveal(legible);
    match j {
        formal::Json::Real(bits) => opentide_real::axiom_reads_back(bits),
        formal::Json::List(of) => {
            assert forall|i: int| 0 <= i < of.len() implies legible(#[trigger] of[i]) by {
                lemma_legible(of[i]);
            }
        },
        formal::Json::Object(of) => {
            assert forall|i: int| 0 <= i < of.len() implies legible((#[trigger] of[i]).1) by {
                lemma_legible(of[i].1);
            }
        },
        _ => {},
    }
}

} // verus!

/// Whether a value is within its bounds, or the first in it that is not; one
/// with a whole number past 64 bits is not, for no module holds one.
#[verus_spec(r =>
    ensures
        match r {
            Ok(()) => is_bounded(*j, deep as nat),
            Err(problem) => starts_at(*j, problem.at) && !(is_bounded(*j, deep as nat) && is_plain(json(*j))),
        },
    decreases deep,
)]
fn bounded(j: &Json, deep: usize) -> Result<(), Problem> {
    proof! { lemma_bounded(*j, deep as nat); }
    if deep == 0 {
        return Err(wrong(j, TOO_DEEP));
    }
    match &j.kind {
        Kind::Huge(..) => Err(wrong(j, "a whole number of 64 bits is expected")),
        Kind::Real(bits) if !finite(*bits) => {
            Err(wrong(j, "no text writes this double: it is no number"))
        }
        Kind::List(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    deep > 0,
                    j.kind == Kind::List(*of),
                    forall|k: int| 0 <= k < i ==> is_bounded(#[trigger] of@[k], (deep - 1) as nat),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                if let Err(problem) = bounded(&of[i], deep - 1) {
                    proof! { lemma_unbounded(*j, deep as nat, i as int); }
                    return Err(problem);
                }
                i += 1;
            }
            Ok(())
        }
        Kind::Object(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    deep > 0,
                    j.kind == Kind::Object(*of),
                    forall|k: int| 0 <= k < i ==> is_bounded((#[trigger] of@[k]).1, (deep - 1) as nat),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                if let Err(problem) = bounded(&of[i].1, deep - 1) {
                    proof! { lemma_unbounded(*j, deep as nat, i as int); }
                    return Err(problem);
                }
                i += 1;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

verus! {

/// Nor is one that holds one that is not.
proof fn lemma_unbounded(j: Json, deep: nat, i: int)
    requires
        deep > 0,
        match j.kind {
            Kind::List(of) => 0 <= i < of@.len() && !(is_bounded(of@[i], (deep - 1) as nat)
                && is_plain(json(of@[i]))),
            Kind::Object(of) => 0 <= i < of@.len() && !(is_bounded(of@[i].1, (deep - 1) as nat)
                && is_plain(json(of@[i].1))),
            _ => false,
        },
    ensures
        !(is_bounded(j, deep) && is_plain(json(j))),
{
    lemma_bounded(j, deep);
    lemma_json(j);
    if is_plain(json(j)) {
        crate::write::lemma_plain(json(j), i);
        match j.kind {
            Kind::List(of) => {
                assert(jsons(of@)[i] == json(of@[i]));
            },
            Kind::Object(of) => {
                assert(members(of@)[i] == (of@[i].0@, json(of@[i].1)));
            },
            _ => {},
        }
    }
}

} // verus!
