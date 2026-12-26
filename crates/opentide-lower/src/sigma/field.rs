//! What an entry of a search looks for, as a predicate, and as a box where nobody defines what it
//! says.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Field, Scalar, Value, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::comes::_VERUS_VERIFIED_asked;
#[cfg(verus_keep_ghost)]
use super::comes::{
    About, Says, are_about, argument_worth, comes, entry_say, keywords_say, lemma_comes_put,
    lemma_comes_wider, lemma_known_comes, list_say, product_say,
};
#[cfg(verus_keep_ghost)]
use super::entry::{entry_says as tells_say, lemma_subject};
#[cfg(verus_keep_ghost)]
use super::keywords::_VERUS_VERIFIED_searched;
#[cfg(verus_keep_ghost)]
use super::kinds::fits;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, all_given, as_given, event, field_of, has_meaning, keywords_have_meaning,
    product_says, somebody_says,
};
#[cfg(verus_keep_ghost)]
use super::modifier::{Modifier, modifiers};
use super::what::{Cannot, unsupported};
use super::{entry, keywords};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Json, Predicate, Term, Why, list, object, text};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
use crate::profile::{Lowers, Profile, Signature};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, worth};
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;

/// One of several values, by an open value's name.
pub(super) fn open(profile: &Profile, name: &str, candidates: Vec<Json>) -> Json {
    let why = profile.unknown(name);
    object(vec![
        ("open", list(candidates)),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ])
}

/// An entry of a map.
#[verus_spec(r =>
    ensures
        comes(r, dialect, entry_say(*f)),
)]
pub(super) fn field(s: &Session<'_>, dialect: Dialect, f: &Field) -> Predicate {
    proof_decl! {
        let ghost says = entry_say(*f);
        let ghost subject = subject_say(*f);
    }
    let made = match &f.name {
        _ if f.fault.is_some() => Err(fault(f)),
        Some(name) => {
            let made = entry::lowered(s, &name.text, f, dialect);
            proof! {
                match &made {
                    Ok(p) => {
                        lemma_known_comes(*p, dialect, tells_say(name.text@, *f), says);
                    }
                    Err(_) => {}
                }
            }
            made
        }
        None => {
            proof_with!(Ghost(dialect));
            let made = keywords::searched(s, &f.values, &f.modifiers, f.at);
            proof! {
                match &made {
                    Ok(p) => {
                        let from = keywords_say(f.values@, modifiers(f.modifiers@));
                        lemma_comes_wider(*p, dialect, from, says);
                    }
                    Err(_) => {}
                }
            }
            made
        }
    };
    match made {
        Ok(made) => {
            let r = entry::put(s, made, f.at);
            proof! { lemma_comes_put(r, made, dialect, says); }
            r
        }
        Err(cannot) => {
            let first = match &f.name {
                Some(name) => {
                    let subject_is = Term::field(&name.text, None);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope| #[trigger]
                            fits(q, w, at, dialect)
                            implies worth(w, subject_is, at, subject(q)) by {
                            lemma_subject(q, w, at, dialect, subject_is, name.text@);
                        }
                    }
                    Argument::Of(subject_is)
                }
                None => Argument::Row,
            };
            proof! { lemma_about_first(first, dialect, subject); }
            // What the profile says of a modifier's box is of an entry that the language allows.
            let known = f.fault.is_none();
            proof_with!(Ghost(dialect), Ghost(subject));
            let r = undefined(s, cannot, first, &f.values, &f.modifiers, known, f.at);
            proof! {
                let from = undefined_say(subject, f.values@, f.modifiers@);
                lemma_comes_wider(r, dialect, from, says);
            }
            r
        }
    }
}

/// A list of keywords without a key.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
    ensures
        comes(r, dialect, list_say(values@)),
)]
pub(super) fn plain_keywords(s: &Session<'_>, values: &[Value], at: ByteSpan) -> Predicate {
    let none: &[Word] = &[];
    proof! { assert(modifiers(none@) =~= Seq::<Modifier>::empty()); }
    proof_decl! { let ghost says = list_say(values@); }
    proof_with!(Ghost(dialect));
    let made = keywords::searched(s, values, none, at);
    match made {
        Ok(of) => {
            proof! {
                let from = keywords_say(values@, modifiers(none@));
                lemma_comes_wider(of, dialect, from, says);
            }
            let r = entry::put(s, of, at);
            proof! { lemma_comes_put(r, of, dialect, says); }
            r
        }
        Err(cannot) => {
            proof_decl! { let ghost subject = |q: Asked| event(q); }
            let first = Argument::Row;
            proof! { lemma_about_first(first, dialect, subject); }
            proof_with!(Ghost(dialect), Ghost(subject));
            let r = undefined(s, cannot, first, values, none, false, at);
            proof! {
                assert(none@ =~= Seq::<Word>::empty());
                lemma_comes_wider(r, dialect, undefined_say(subject, values@, none@), says);
            }
            r
        }
    }
}

/// An entry that says nothing the language defines: a box over what it is about, its values and
/// its modifiers. `known` says that the profile's answers for a modifier's box may hold for it.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(subject): Ghost<Subject>,
    requires
        are_about(seq![first], dialect, about_say(subject, Seq::empty())),
    ensures
        comes(r, dialect, undefined_say(subject, values@, ms@)),
)]
fn undefined(
    s: &Session<'_>,
    what: Cannot,
    first: Argument,
    values: &[Value],
    ms: &[Word],
    known: bool,
    at: ByteSpan,
) -> Predicate {
    let Cannot(name, why) = what;
    let mut known = known;
    let mut args = vec![first];
    let mut n = 0;
    proof! {
        assert(args@ =~= seq![first]);
        assert(values@.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= values@.len(),
            are_about(args@, dialect, about_say(subject, all_given(values@.take(n as int)))),
        decreases values@.len() - n
    ))]
    while n < values.len() {
        proof! { assert(values@.take(n + 1).drop_last() =~= values@.take(n as int)); }
        match constant(&values[n].of) {
            Some(of) => {
                proof! {
                    let v = as_given(values@[n as int].of)->0;
                    let arg = Argument::Of(of);
                    assert forall|w: World, at: Scope| #[trigger] argument_worth(w, arg, at, v) by {
                        assert(worth(w, of, at, v));
                    }
                    let rest = all_given(values@.take(n as int));
                    lemma_about_more(args@, arg, dialect, subject, rest, v);
                }
                args.push(Argument::Of(of));
            }
            // Two values that YAML reads as nothing of Sigma's are two questions.
            None => known = false,
        }
        n += 1;
    }
    proof_decl! { let ghost given = all_given(values@); }
    let mut n = 0;
    proof! {
        assert(values@.take(values@.len() as int) =~= values@);
        assert(given + texts(ms@.take(0)) =~= given);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= ms@.len(),
            are_about(args@, dialect, about_say(subject, given + texts(ms@.take(n as int)))),
        decreases ms@.len() - n
    ))]
    while n < ms.len() {
        let modifier = Term::text(&ms[n].text);
        let arg = Argument::Named("modifier".to_owned(), modifier);
        proof! {
            let v = Means::Str(ms@[n as int].text@);
            assert forall|w: World, at: Scope| #[trigger] argument_worth(w, arg, at, v) by {
                lemma_text_worth(w, modifier, at, ms@[n as int].text@);
            }
            lemma_about_more(args@, arg, dialect, subject, given + texts(ms@.take(n as int)), v);
            assert((given + texts(ms@.take(n as int))).push(v)
                =~= given + texts(ms@.take(n + 1)));
        }
        args.push(arg);
        n += 1;
    }
    proof_decl! {
        let ghost rest = given + texts(ms@);
        let ghost about = about_say(subject, rest);
    }
    proof! { assert(ms@.take(ms@.len() as int) =~= ms@); }
    let made = if known {
        signed(s, &name, why, args)
    } else {
        Boxed::new(&name, why, args)
    };
    proof_with!(Ghost(dialect), Ghost(about));
    let r = super::comes::asked(s, made, at);
    proof! { lemma_undefined(r, dialect, made.name@, subject, values@, ms@); }
    r
}

/// The box of a modifier, with what the profile says of its answers.
#[verus_spec(r =>
    ensures
        r.name@ == name@,
        r.args == args,
)]
fn signed(s: &Session<'_>, name: &str, why: Why, args: Vec<Argument>) -> Boxed {
    match signature(s, name) {
        Some(signature) => signature.of(name, args),
        None => Boxed::new(name, why, args),
    }
}

/// What the profile says of a modifier's box, where it has a row for one.
// unproved(no-promise): what the profile says of a box's answers, which `seal` checks
#[verus_verify(external_body)]
fn signature(s: &Session<'_>, name: &str) -> Option<&'static Signature> {
    match s.profile.row("modifier", name).map(|row| &row.lowers) {
        Some(Lowers::Box(signature)) => Some(signature),
        _ => None,
    }
}

/// The box of an entry with an error: its last modifier, or its value where it has none.
#[verus_spec(r =>
    ensures
        r.1 is Unsupported,
        r.0@ == "value"@ || exists|i: int|
            0 <= i < f.modifiers@.len() && #[trigger] f.modifiers@[i].text@ == r.0@,
)]
fn fault(f: &Field) -> Cannot {
    match f.modifiers.last() {
        Some(last) => unsupported(&last.text),
        None => unsupported("value"),
    }
}

/// A value as a constant.
#[verus_spec(r =>
    ensures
        match r {
            Some(t) => {
                &&& as_given(*of) is Some
                &&& crate::made::plainly(t.formal())
                &&& forall|w: World, at: Scope| #[trigger] worth(w, t, at, as_given(*of)->0)
            },
            None => as_given(*of) is None,
        },
)]
pub(super) fn constant(of: &Scalar) -> Option<Term> {
    let made = match of {
        Scalar::Null => Constant::Missing,
        Scalar::Bool(b) => Constant::Bool(*b),
        Scalar::Int(n) => Constant::Int(*n),
        Scalar::Real(x) => Constant::Real(*x),
        Scalar::Text(text) => Constant::Text(text.clone()),
        Scalar::Unread => return None,
    };
    proof_decl! { let ghost made_is = made; }
    let term = Term::constant(made);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, term, at, as_given(*of)->0) by {
            lemma_constant_worth(w, made_is, term, at);
        }
    }
    Some(term)
}

verus! {

/// What an entry is about, of what is asked.
#[cfg(verus_keep_ghost)]
type Subject = spec_fn(Asked) -> Means;

/// What an entry is about: its field, or with no name the whole event.
spec fn subject_say(f: Field) -> Subject {
    |q: Asked|
        match f.name {
            Some(name) => field_of(q, name.text@),
            None => event(q),
        }
}

/// What a box of an entry is about: its subject, and then these.
spec fn about_say(subject: Subject, rest: Seq<Means>) -> About {
    |q: Asked| seq![subject(q)] + rest
}

/// The texts of some modifiers.
spec fn texts(ms: Seq<Word>) -> Seq<Means> {
    ms.map_values(|m: Word| Means::Str(m.text@))
}

/// What is said of an entry that says nothing the language defines.
spec fn undefined_say(subject: Subject, values: Seq<Value>, ms: Seq<Word>) -> Says {
    |q: Asked| meaning::undefined(q, subject(q), values, ms)
}

/// The subject alone is what a box of no values and no modifiers is about.
proof fn lemma_about_first(first: Argument, dialect: Dialect, subject: Subject)
    requires
        forall|q: Asked, w: World, at: Scope| #[trigger]
            fits(q, w, at, dialect) ==> argument_worth(w, first, at, subject(q)),
    ensures
        are_about(seq![first], dialect, about_say(subject, Seq::empty())),
{
    reveal(are_about);
}

/// One more argument is one more thing that a box is about.
proof fn lemma_about_more(
    args: Seq<Argument>,
    arg: Argument,
    dialect: Dialect,
    subject: Subject,
    rest: Seq<Means>,
    v: Means,
)
    requires
        are_about(args, dialect, about_say(subject, rest)),
        forall|w: World, at: Scope| #[trigger] argument_worth(w, arg, at, v),
    ensures
        are_about(args.push(arg), dialect, about_say(subject, rest.push(v))),
{
    reveal(are_about);
    let (before, after) = (about_say(subject, rest), about_say(subject, rest.push(v)));
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies {
        &&& args.push(arg).len() == after(q).len()
        &&& forall|i: int|
            0 <= i < args.push(arg).len() ==> argument_worth(
                w,
                #[trigger] args.push(arg)[i],
                at,
                after(q)[i],
            )
    } by {
        assert(after(q) =~= before(q).push(v));
        assert forall|i: int| 0 <= i < args.push(arg).len() implies argument_worth(
            w,
            #[trigger] args.push(arg)[i],
            at,
            after(q)[i],
        ) by {
            if i < args.len() {
                assert(argument_worth(w, args[i], at, before(q)[i]));
            }
        }
    }
}

/// A product that is asked by any name about an entry's parts is somebody that says something.
proof fn lemma_undefined(
    r: Predicate,
    dialect: Dialect,
    name: Seq<char>,
    subject: Subject,
    values: Seq<Value>,
    ms: Seq<Word>,
)
    requires
        comes(r, dialect, product_say(name, about_say(subject, all_given(values) + texts(ms)))),
    ensures
        comes(r, dialect, undefined_say(subject, values, ms)),
{
    let about = about_say(subject, all_given(values) + texts(ms));
    let (from, says) = (product_say(name, about), undefined_say(subject, values, ms));
    assert forall|q: Asked, f| q.regex == dialect && #[trigger] from(q)(f) implies says(q)(f) by {
        let all = about(q);
        assert(product_says(q, name, all)(f));
        assert(somebody_says(q, all)(f));
        let theirs = seq![subject(q)] + all_given(values) + ms.map_values(
            |m: Word| Means::Str(m.text@),
        );
        assert(theirs =~= all);
    }
    lemma_comes_wider(r, dialect, from, says);
}

} // verus!
