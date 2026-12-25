//! A tenant's exclusions compiled into a query: every entry that applies is in
//! it, or the rule is refused (exclusions 1.0, "An entry that applies and
//! cannot be compiled").
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`):
//!
//! - **None is dropped** ([`written_with`]): where it gives a query, each entry
//!   that applies, the rule's and the file's, is named among its entries and has
//!   text of its own in it (`carries`); no other entry is named; and no name is in
//!   both lists. Where it gives none, it says why.
//! - **The author's part is the author's**: each piece the result calls the
//!   query's has the query's own bytes (`honest`).
//!
//! What an entry's text means in the platform's language is that language's
//! module's, held by the specifications' goldens. That the text is there is
//! read from the result ([`unplaced`]), so a language whose writer left an entry
//! out refuses the rule.

use jiff::civil::Date;
use opentide_core::codes;
use opentide_core::stitched::{Piece, Stitched, Whose};
use opentide_schema::objects::platform::Exclusion;
use vstd::prelude::*;

use super::chosen::{Placed, chosen, twice};
#[cfg(verus_keep_ghost)]
use super::chosen::{applies_to, is_chosen};
use super::{
    Culprit, Fault, Finding, Language, Part, RULE_SOURCE, Target, Term, WORKSPACE_SOURCE,
    adds_alerts_faults, attributed, language_fault, let_findings, lets, raw_faults, refusal,
    shadowed_lets,
};
#[cfg(verus_keep_ghost)]
use opentide_core::stitched::honest;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

/// A query with its exclusions, and whose each part of it is.
#[verus_verify(external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Written {
    /// The query, as [`compile_with`](super::compile_with) gives it.
    pub query: String,
    /// The pieces of `query` that are the author's, and those each entry adds, by
    /// its place in `entries`. What is in no piece joins them.
    pub pieces: Vec<Piece>,
    /// The entries that apply, each with its home ([`RULE_SOURCE`] or
    /// [`WORKSPACE_SOURCE`]) and its name.
    pub entries: Vec<(&'static str, String)>,
}

#[verus_verify]
impl Written {
    /// `base` with no entry.
    #[verus_spec(r =>
        ensures
            r.query@ == base@,
            r.entries@.len() == 0,
            honest(r.pieces@, encode_utf8(r.query@), encode_utf8(base@)),
    )]
    pub fn alone(base: &str) -> Self {
        let (query, pieces) = Stitched::around(base).whole().done();
        proof! { assert(Seq::<char>::empty() + base@ =~= base@); }
        Self {
            query,
            pieces,
            entries: Vec::new(),
        }
    }
}

/// The text one tenant's entries compile to, faulty or not; empty when the
/// platform cannot write one of them, so nothing is sent.
#[verus_verify]
pub(super) struct Assembled {
    pub(super) written: Written,
    pub(super) faults: Vec<Fault>,
}

/// An entry that applies: its index in the rule's list (`None` for one of the
/// file's), and itself.
pub(super) type Applying<'e> = (Option<usize>, &'e Exclusion);

/// The query `base` of a block with the entries of the rule (`exclusions`) and
/// of the file (`shared`) that apply to `tenant` on `date`, with whose each part
/// of it is.
///
/// # Errors
///
/// [`compile_with`](super::compile_with)'s.
#[verus_spec(r =>
    ensures
        match r {
            Ok(written) => carries(written, exclusions@, shared@, tenant@, date) && honest(
                written.pieces@,
                encode_utf8(written.query@),
                encode_utf8(base@),
            ) && forall|i: int, j: int|
                0 <= i < exclusions@.len() && 0 <= j < shared@.len() ==> (
                #[trigger] exclusions@[i]).name@ != (#[trigger] shared@[j]).name@,
            Err(findings) => findings@.len() > 0,
        },
)]
pub fn written_with(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    target: &Target,
    tenant: &str,
    date: Date,
) -> Result<Written, Vec<Finding>> {
    let both = in_both(exclusions, shared);
    if !both.is_empty() {
        return Err(both);
    }
    let assembled = assembled(base, exclusions, shared, target, tenant, date);
    if assembled.faults.is_empty() {
        Ok(assembled.written)
    } else {
        Err(findings_of(assembled.faults))
    }
}

/// The finding of each fault.
#[verus_spec(r => ensures r@.len() == faults@.len())]
fn findings_of(faults: Vec<Fault>) -> Vec<Finding> {
    let mut found = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it => invariant found@.len() == it.index@))]
    for fault in faults {
        found.push(fault.finding);
    }
    found
}

/// [`written_with`]'s text, kept when something is wrong with it: an editor
/// shows it beside its findings.
#[verus_spec(r =>
    ensures
        r.faults@.len() == 0 ==> carries(r.written, exclusions@, shared@, tenant@, date)
            && honest(r.written.pieces@, encode_utf8(r.written.query@), encode_utf8(base@)),
)]
pub(super) fn assembled(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    target: &Target,
    tenant: &str,
    date: Date,
) -> Assembled {
    let own = chosen(exclusions, tenant, date);
    let file = chosen(shared, tenant, date);
    let applying = in_turn(&own, &file);
    if applying.is_empty() {
        proof! { lemma_none(own@, file@, exclusions@, shared@, tenant@, date); }
        return Assembled {
            written: Written::alone(base),
            faults: Vec::new(),
        };
    }
    let target = target_on(target, tenant);
    let target = held(&target);
    let Some(language) = language_of(target) else {
        return uncompiled(target);
    };
    let faults = known_faults(language, target, base, &own, &applying);
    let gathered = gather(language, target, base, &applying, faults);
    let mut faults = gathered.faults;
    let terms = gathered.terms;
    if gathered.refused {
        return Assembled {
            written: Written::alone(""),
            faults,
        };
    }
    let (query, pieces) = joined(language, base, &own, &terms);
    if let Some(at) = unplaced(&pieces, terms.len()) {
        // An entry whose fault is known already is not told twice.
        if faults.is_empty() {
            faults.push(left_out(terms[at].0, terms[at].1));
        }
    } else if let Some(fault) = checked(language, base, &query, &own, &terms, &faults) {
        faults.push(fault);
    }
    let entries = named(&terms);
    proof! {
        if faults@.len() == 0 {
            lemma_carried(Written { query, pieces, entries }, own@, file@, exclusions@, shared@, tenant@, date);
        }
    }
    Assembled {
        written: Written {
            query,
            pieces,
            entries,
        },
        faults,
    }
}

/// The rule's entries that apply, then the file's.
#[verus_spec(r => ensures r@ == turns(own@, file@))]
fn in_turn<'e>(own: &[Placed<'e>], file: &[Placed<'e>]) -> Vec<Applying<'e>> {
    let mut all: Vec<Applying<'e>> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= own@.len(),
            all@ =~= turns(own@, file@).take(at as int),
        decreases own@.len() - at,
    ))]
    while at < own.len() {
        all.push((Some(own[at].0), own[at].1));
        at += 1;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= file@.len(),
            all@ =~= turns(own@, file@).take(own@.len() + at),
        decreases file@.len() - at,
    ))]
    while at < file.len() {
        all.push((None, file[at].1));
        at += 1;
    }
    proof! { assert(all@ =~= turns(own@, file@)); }
    all
}

/// Each entry as a term of the filter, and the faults, those found before
/// first. With `refused`, one of them the platform cannot write.
#[verus_verify]
struct Gathered<'e> {
    terms: Vec<(Option<usize>, &'e Exclusion, Term<'e>)>,
    faults: Vec<Fault>,
    refused: bool,
}

/// The term of each of `applying`, in turn: with none refused, every one of them
/// has its term; with one refused, a fault says so.
#[verus_spec(r =>
    ensures
        r.refused ==> r.faults@.len() > 0,
        !r.refused ==> r.terms@.len() == applying@.len(),
        !r.refused ==> forall|k: int|
            0 <= k < applying@.len() ==> (#[trigger] r.terms@[k]).0 == applying@[k].0
                && r.terms@[k].1 == applying@[k].1,
        r.faults@.len() >= faults@.len(),
)]
fn gather<'e>(
    language: Language<'_>,
    target: &Target,
    base: &str,
    applying: &[Applying<'e>],
    faults: Vec<Fault>,
) -> Gathered<'e> {
    let mut all = Gathered {
        terms: Vec::new(),
        faults,
        refused: false,
    };
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= applying@.len(),
            all.refused ==> all.faults@.len() > 0,
            all.faults@.len() >= faults@.len(),
            !all.refused ==> all.terms@.len() == at,
            !all.refused ==> forall|k: int|
                0 <= k < at ==> (#[trigger] all.terms@[k]).0 == applying@[k].0 && all.terms@[k].1
                    == applying@[k].1,
        decreases applying@.len() - at,
    ))]
    while at < applying.len() {
        let (index, entry) = applying[at];
        match term(language, target, base, index, entry) {
            Ok(term) => all.terms.push((index, entry, term)),
            Err(fault) => {
                all.refused = true;
                all.faults.push(fault);
            }
        }
        at += 1;
    }
    all
}

/// `entry` as a term of the filter, or why it cannot be one of `base`.
// unproved(library): the language's module writes it, over the parser and the catalog of the
// platform; what this gives is a term or a fault, whichever
#[verus_verify(external_body)]
fn term<'e>(
    language: Language<'_>,
    target: &Target,
    base: &str,
    index: Option<usize>,
    entry: &'e Exclusion,
) -> Result<Term<'e>, Fault> {
    let fault = |code, message, condition| Fault {
        finding: Finding {
            code,
            index,
            message,
        },
        culprit: culprit(index, entry),
        condition,
    };
    match language.term(entry) {
        Ok(Some(term)) => match language.misplaced(base, entry, &term) {
            Some((code, condition, why)) => Err(fault(
                code,
                format!("exclusion `{}`: {why}", entry.name),
                condition,
            )),
            None => Ok(term),
        },
        Ok(None) => Err(fault(
            codes::EXCLUSION_INVALID,
            format!(
                "exclusion `{}`: it has neither `match` nor `raw`",
                entry.name
            ),
            None,
        )),
        Err((condition, refused)) => Err(fault(
            refused.code,
            refused.message(target.platform, entry),
            Some(condition),
        )),
    }
}

/// The first of `count` entries with no text of its own among `pieces`.
#[verus_spec(r =>
    ensures
        match r {
            None => forall|n: int| 0 <= n < count ==> #[trigger] has_text(pieces@, n),
            Some(at) => at < count && !has_text(pieces@, at as int),
        },
)]
fn unplaced(pieces: &[Piece], count: usize) -> Option<usize> {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= count,
            forall|n: int| 0 <= n < at ==> #[trigger] has_text(pieces@, n),
        decreases count - at,
    ))]
    while at < count {
        if !is_placed(pieces, at) {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Whether entry `number` has text of its own among `pieces`.
#[verus_spec(r => ensures r == has_text(pieces@, number as int))]
fn is_placed(pieces: &[Piece], number: usize) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= pieces@.len(),
            forall|p: int| 0 <= p < at ==> !is_text_of(#[trigger] pieces@[p], number as int),
        decreases pieces@.len() - at,
    ))]
    while at < pieces.len() {
        let one = pieces[at];
        let own = match one.of {
            Whose::Entry(of) => of == number,
            Whose::Query(_) => false,
        };
        if own && one.start < one.end {
            proof! { assert(is_text_of(pieces@[at as int], number as int)); }
            return true;
        }
        at += 1;
    }
    false
}

/// The home and the name of each term's entry.
#[verus_spec(r =>
    ensures
        r@.len() == terms@.len(),
        forall|k: int|
            0 <= k < terms@.len() ==> (#[trigger] r@[k]).0@ == home_of(terms@[k].0) && r@[k].1@
                == terms@[k].1.name@,
)]
fn named(terms: &[(Option<usize>, &Exclusion, Term<'_>)]) -> Vec<(&'static str, String)> {
    let mut found: Vec<(&'static str, String)> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= terms@.len(),
            found@.len() == at,
            forall|k: int|
                0 <= k < at ==> (#[trigger] found@[k]).0@ == home_of(terms@[k].0) && found@[k].1@
                    == terms@[k].1.name@,
        decreases terms@.len() - at,
    ))]
    while at < terms.len() {
        let home = if terms[at].0.is_some() {
            RULE_SOURCE
        } else {
            WORKSPACE_SOURCE
        };
        found.push((home, terms[at].1.name.clone()));
        at += 1;
    }
    found
}

/// The names a rule's list and the file's entries that target its block share.
#[verus_spec(r =>
    ensures
        r@.len() == 0 ==> forall|i: int, j: int|
            0 <= i < exclusions@.len() && 0 <= j < shared@.len() ==> (
            #[trigger] exclusions@[i]).name@ != (#[trigger] shared@[j]).name@,
        r@.len() > 0 ==> exists|i: int, j: int|
            0 <= i < exclusions@.len() && 0 <= j < shared@.len() && (
            #[trigger] exclusions@[i]).name@ == (#[trigger] shared@[j]).name@,
)]
fn in_both(exclusions: &[Exclusion], shared: &[Exclusion]) -> Vec<Finding> {
    let mut found = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= exclusions@.len(),
            found@.len() == 0 ==> forall|i: int, j: int|
                0 <= i < at && 0 <= j < shared@.len() ==> (#[trigger] exclusions@[i]).name@ != (
                #[trigger] shared@[j]).name@,
            found@.len() > 0 ==> exists|i: int, j: int|
                0 <= i < exclusions@.len() && 0 <= j < shared@.len() && (
                #[trigger] exclusions@[i]).name@ == (#[trigger] shared@[j]).name@,
        decreases exclusions@.len() - at,
    ))]
    while at < exclusions.len() {
        let entry = &exclusions[at];
        if is_in(shared, entry.name.as_str()) {
            found.push(shared_name(at, entry));
        }
        at += 1;
    }
    found
}

/// Whether an entry of `entries` has the name `name`.
#[verus_spec(r =>
    ensures r == exists|j: int| 0 <= j < entries@.len() && (#[trigger] entries@[j]).name@ == name@,
)]
fn is_in(entries: &[Exclusion], name: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= entries@.len(),
            forall|j: int| 0 <= j < at ==> (#[trigger] entries@[j]).name@ != name@,
        decreases entries@.len() - at,
    ))]
    while at < entries.len() {
        if entries[at].name.as_str() == name {
            return true;
        }
        at += 1;
    }
    false
}

/// `exclusion_duplicate` for a name both lists hold.
#[verus_verify(external_body)]
fn shared_name(index: usize, entry: &Exclusion) -> Finding {
    Finding {
        code: codes::EXCLUSION_DUPLICATE,
        index: Some(index),
        message: format!(
            "exclusion `{}`: the name is also an entry of exclusions.toml that targets \
             this rule",
            entry.name
        ),
    }
}

/// Entries that apply together under one name (`exclusion_duplicate`): the
/// record of applied exclusions tells them apart by name alone.
#[verus_verify(external_body)]
fn duplicate_names(own: &[Placed<'_>]) -> Vec<Finding> {
    twice(own)
        .into_iter()
        .map(|at| {
            let (index, entry) = own[at];
            Finding {
                code: codes::EXCLUSION_DUPLICATE,
                index: Some(index),
                message: format!("exclusion `{}`: the name is used twice", entry.name),
            }
        })
        .collect()
}

/// The faults of the entries before any is written.
// unproved(library): each reads a query or a `raw` with the platform's parser
#[verus_verify(external_body)]
fn known_faults(
    language: Language<'_>,
    target: &Target,
    base: &str,
    own: &[Placed<'_>],
    applying: &[Applying<'_>],
) -> Vec<Fault> {
    let mut findings = duplicate_names(own);
    findings.extend(let_findings(own));
    findings.extend(shadowed_lets(base, own));
    findings.extend(raw_faults(language, own));
    findings.extend(language.reserved(base).map(|message| Finding {
        code: codes::EXCLUSION_DUPLICATE,
        index: None,
        message,
    }));
    let mut faults: Vec<Fault> = findings
        .into_iter()
        .map(|finding| Fault {
            culprit: finding.index.map_or(Culprit::Together, Culprit::Rule),
            finding,
            condition: None,
        })
        .collect();
    faults.extend(adds_alerts_faults(target, applying));
    faults
}

/// `base` with the terms, as the language writes them.
// unproved(library): the language's module writes it; `unplaced` reads that every term is in
// what it gives
#[verus_verify(external_body)]
#[verus_spec(r => ensures honest(r.1@, encode_utf8(r.0@), encode_utf8(base@)))]
fn joined(
    language: Language<'_>,
    base: &str,
    own: &[Placed<'_>],
    terms: &[(Option<usize>, &Exclusion, Term<'_>)],
) -> (String, Vec<Piece>) {
    let all: Vec<Term<'_>> = terms.iter().map(|(_, _, term)| term.clone()).collect();
    language.assemble(base, &lets(own), &all).done()
}

/// What the language's check says of `query` that it does not say of `base`,
/// where nothing else is wrong with the entries.
// unproved(library): it runs the platform's parser and checks
#[verus_verify(external_body)]
fn checked(
    language: Language<'_>,
    base: &str,
    query: &str,
    own: &[Placed<'_>],
    terms: &[(Option<usize>, &Exclusion, Term<'_>)],
    faults: &[Fault],
) -> Option<Fault> {
    if !faults
        .iter()
        .all(|fault| fault.finding.code == codes::EXCLUSION_ADDS_ALERTS)
    {
        return None;
    }
    let error = language_fault(language, base, query)?;
    Some(attributed(language, base, &lets(own), terms, &error))
}

/// The fault of an entry the language's module wrote nothing for.
#[verus_verify(external_body)]
fn left_out(index: Option<usize>, entry: &Exclusion) -> Fault {
    Fault {
        finding: Finding {
            code: codes::EXCLUSION_QUERY,
            index,
            message: format!(
                "exclusion `{}`: opentide could not write it into the rule",
                entry.name
            ),
        },
        culprit: culprit(index, entry),
        condition: None,
    }
}

#[verus_verify(external_body)]
pub(super) fn culprit(index: Option<usize>, entry: &Exclusion) -> Culprit {
    index.map_or_else(|| Culprit::Workspace(entry.name.clone()), Culprit::Rule)
}

/// What [`assembled`] says of a block no language writes exclusions for.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r.faults@.len() > 0)]
fn uncompiled(target: &Target) -> Assembled {
    let platform = target.platform.as_str();
    let why = if let Part::Nothing(kind) = target.part {
        format!("{kind} of {platform} cannot take exclusions")
    } else {
        refusal(platform, None).unwrap_or_default()
    };
    Assembled {
        written: Written::alone(""),
        faults: vec![Fault {
            finding: Finding {
                code: codes::EXCLUSION_UNSUPPORTED,
                index: None,
                message: why,
            },
            culprit: Culprit::Together,
            condition: None,
        }],
    }
}

/// What `tenant` takes the entries in.
#[verus_verify(external_body)]
fn target_on<'t>(target: &'t Target, tenant: &str) -> std::borrow::Cow<'t, Target> {
    target.on(tenant)
}

/// The language `target` is written in, when opentide compiles its exclusions.
#[verus_verify(external_body)]
fn language_of(target: &Target) -> Option<Language<'_>> {
    Language::of(target)
}

/// The target a tenant's `Cow` holds.
#[expect(clippy::ptr_arg, reason = "it is the proof's way through the `Cow`")]
#[verus_verify(external_body)]
fn held<'t>(target: &'t std::borrow::Cow<'_, Target>) -> &'t Target {
    target
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTarget(Target);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLanguage<'t>(Language<'t>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTerm<'e>(Term<'e>);

/// `piece` is text of entry `number`.
pub open spec fn is_text_of(piece: Piece, number: int) -> bool {
    piece.start < piece.end && (piece.of matches Whose::Entry(of) && of == number)
}

/// Entry `number` has text of its own.
pub open spec fn has_text(pieces: Seq<Piece>, number: int) -> bool {
    exists|p: int| 0 <= p < pieces.len() && is_text_of(#[trigger] pieces[p], number)
}

/// Where an entry is written: `rule` with an index in the rule's list, else `workspace`.
pub open spec fn home_of(index: Option<usize>) -> Seq<char> {
    if index is Some {
        RULE_SOURCE@
    } else {
        WORKSPACE_SOURCE@
    }
}

/// `written` names the entry `name` of `home`, and has text for it.
pub open spec fn has_entry(written: Written, home: Seq<char>, name: Seq<char>) -> bool {
    exists|k: int|
        0 <= k < written.entries@.len() && (#[trigger] written.entries@[k]).0@ == home
            && written.entries@[k].1@ == name && has_text(written.pieces@, k)
}

/// Each entry of `entries` that applies is in `written`, as one of `home`.
pub open spec fn has_each(
    written: Written,
    home: Seq<char>,
    entries: Seq<Exclusion>,
    tenant: Seq<char>,
    date: Date,
) -> bool {
    forall|i: int|
        0 <= i < entries.len() && applies_to(#[trigger] entries[i], tenant, date) ==> has_entry(
            written,
            home,
            entries[i].name@,
        )
}

/// `name` is that of an entry of `entries` that applies.
pub open spec fn is_applying(
    entries: Seq<Exclusion>,
    name: Seq<char>,
    tenant: Seq<char>,
    date: Date,
) -> bool {
    exists|i: int|
        0 <= i < entries.len() && applies_to(#[trigger] entries[i], tenant, date)
            && entries[i].name@ == name
}

/// `written` has each entry that applies, the rule's as the rule's and the file's as the
/// file's, and names no other.
pub open spec fn carries(
    written: Written,
    own: Seq<Exclusion>,
    shared: Seq<Exclusion>,
    tenant: Seq<char>,
    date: Date,
) -> bool {
    &&& has_each(written, RULE_SOURCE@, own, tenant, date)
    &&& has_each(written, WORKSPACE_SOURCE@, shared, tenant, date)
    &&& forall|k: int|
        0 <= k < written.entries@.len() ==> {
            let entry = #[trigger] written.entries@[k];
            ||| entry.0@ == RULE_SOURCE@ && is_applying(own, entry.1@, tenant, date)
            ||| entry.0@ == WORKSPACE_SOURCE@ && is_applying(shared, entry.1@, tenant, date)
        }
}

/// The rule's entries, then the file's.
pub open spec fn turns<'e>(own: Seq<Placed<'e>>, file: Seq<Placed<'e>>) -> Seq<Applying<'e>> {
    Seq::new(
        own.len() + file.len(),
        |k: int|
            if k < own.len() {
                (Some(own[k].0), own[k].1)
            } else {
                (None, file[k - own.len()].1)
            },
    )
}

/// With no entry chosen, none applies.
proof fn lemma_none(
    own: Seq<Placed<'_>>,
    file: Seq<Placed<'_>>,
    exclusions: Seq<Exclusion>,
    shared: Seq<Exclusion>,
    tenant: Seq<char>,
    date: Date,
)
    requires
        turns(own, file).len() == 0,
        is_chosen(own, exclusions, tenant, date),
        is_chosen(file, shared, tenant, date),
    ensures
        forall|i: int| 0 <= i < exclusions.len() ==> !applies_to(#[trigger] exclusions[i], tenant, date),
        forall|i: int| 0 <= i < shared.len() ==> !applies_to(#[trigger] shared[i], tenant, date),
{
    assert forall|i: int| 0 <= i < exclusions.len() implies !applies_to(
        #[trigger] exclusions[i],
        tenant,
        date,
    ) by {
        if applies_to(exclusions[i], tenant, date) {
            assert(super::chosen::holds_place(own, i));
        }
    }
    assert forall|i: int| 0 <= i < shared.len() implies !applies_to(
        #[trigger] shared[i],
        tenant,
        date,
    ) by {
        if applies_to(shared[i], tenant, date) {
            assert(super::chosen::holds_place(file, i));
        }
    }
}

/// A result with an entry and text for each of the chosen carries them.
proof fn lemma_carried(
    written: Written,
    own: Seq<Placed<'_>>,
    file: Seq<Placed<'_>>,
    exclusions: Seq<Exclusion>,
    shared: Seq<Exclusion>,
    tenant: Seq<char>,
    date: Date,
)
    requires
        is_chosen(own, exclusions, tenant, date),
        is_chosen(file, shared, tenant, date),
        written.entries@.len() == turns(own, file).len(),
        forall|k: int|
            0 <= k < written.entries@.len() ==> (#[trigger] written.entries@[k]).0@ == home_of(
                turns(own, file)[k].0,
            ) && written.entries@[k].1@ == turns(own, file)[k].1.name@,
        forall|n: int| 0 <= n < written.entries@.len() ==> #[trigger] has_text(written.pieces@, n),
    ensures
        carries(written, exclusions, shared, tenant, date),
{
    let all = turns(own, file);
    assert forall|i: int|
        0 <= i < exclusions.len() && applies_to(#[trigger] exclusions[i], tenant, date) implies
        has_entry(written, RULE_SOURCE@, exclusions[i].name@) by {
        assert(super::chosen::holds_place(own, i));
        let k = choose|k: int| 0 <= k < own.len() && (#[trigger] own[k]).0 == i;
        assert(all[k].1 == own[k].1);
        assert(written.entries@[k].0@ == home_of(all[k].0));
        assert(has_text(written.pieces@, k));
    }
    assert forall|i: int|
        0 <= i < shared.len() && applies_to(#[trigger] shared[i], tenant, date) implies has_entry(
        written,
        WORKSPACE_SOURCE@,
        shared[i].name@,
    ) by {
        assert(super::chosen::holds_place(file, i));
        let k = choose|k: int| 0 <= k < file.len() && (#[trigger] file[k]).0 == i;
        let at = own.len() + k;
        assert(all[at].1 == file[k].1);
        assert(written.entries@[at].0@ == home_of(all[at].0));
        assert(has_text(written.pieces@, at));
    }
    assert forall|k: int| 0 <= k < written.entries@.len() implies {
        let entry = #[trigger] written.entries@[k];
        ||| entry.0@ == RULE_SOURCE@ && is_applying(exclusions, entry.1@, tenant, date)
        ||| entry.0@ == WORKSPACE_SOURCE@ && is_applying(shared, entry.1@, tenant, date)
    } by {
        if k < own.len() {
            assert(applies_to(exclusions[own[k].0 as int], tenant, date));
        } else {
            let j = k - own.len();
            assert(applies_to(shared[file[j].0 as int], tenant, date));
        }
    }
}

} // verus!
