//! The clauses of a query: a field with its value or its group of values,
//! `CIDR(…)`, free text, and what connects them.
//!
//! What is proved: `clause` is true of an event exactly when `meaning::clause`
//! says so, for every tree that a query is read as.
use opentide_core::ByteSpan;
use opentide_datadog::reading::{Asks, Field, Kind, Part, Says, Sign, Value as Written};
use opentide_mir::network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
use vstd::prelude::*;

use super::bounds::Bound;
#[cfg(verus_keep_ghost)]
use super::bounds::views;
use super::fields::{other_key, same};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, field_of, key_of, other, text_in, value_of};
use super::number::{odd_bound, odd_end};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::place::each_when;
#[cfg(verus_keep_ghost)]
use super::scan::terms;
use super::scan::{self, Letter};
#[cfg(verus_keep_ghost)]
use super::values::named;
use super::values::{Leaf, leaf};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says;
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, beside, decided, lemma_made_so_tells, passes};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_compared, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::Truth;

/// How deep in predicates a connective may be and still be lowered, `not`
/// counting two since it settles what it negates. What is deeper is a box. How
/// deep a module may nest is bounded: at this depth the deepest of these is 44
/// objects and lists deep. And the checker of `opentide-mir` takes a stack frame
/// or more for each predicate: a debug build overflows 1 MB a little above 20.
#[verus_spec(r =>
    ensures
        r == meaning::deep(),
)]
const fn deep() -> usize {
    14
}

/// The column that a field is; none for `*`.
#[verus_spec(r =>
    ensures
        match r { Some(name) => Some(name@), None => None } == field_of(*field),
)]
pub fn target(field: &Field) -> Option<String> {
    match field.kind {
        Kind::All => None,
        Kind::Name | Kind::Quoted => Some(stored(&scan::text(&scan::read(&field.text)))),
    }
}

/// Whether a field's name has a wildcard, or nothing in it but a sigil.
#[verus_spec(r =>
    ensures
        r == meaning::odd_field(*field),
)]
fn odd_field(field: &Field) -> bool {
    match field.kind {
        Kind::All => false,
        Kind::Name | Kind::Quoted => odd_name(&scan::read(&field.text)),
    }
}

/// The same of a name.
#[verus_spec(r =>
    ensures
        r == meaning::odd_name(of@),
)]
fn odd_name(of: &[Letter]) -> bool {
    let text = scan::text(of);
    proof! {
        reveal_strlit("");
        if text@.len() == 0 {
            assert(text@ =~= ""@);
        }
    }
    scan::wild(of) || same(&text, "") || same(&text, "@") || same(&text, "#")
}

/// The text of a value that is a term or a phrase.
#[verus_spec(r =>
    ensures
        match r { Some(text) => Some(text@), None => None } == text_in(*of),
)]
fn source(of: &Written) -> Option<&String> {
    match &of.asks {
        Asks::Term(source) | Asks::Phrase(source) => Some(source),
        _ => None,
    }
}

/// The texts of values that make one test with several values.
#[verus_spec(r =>
    ensures
        r is Some == meaning::all_plain(named(name), of@),
        r matches Some(all) ==> terms(all@) =~= of@.map_values(|one: Written| meaning::read(text_in(one)->0)),
)]
pub fn plain(name: Option<&str>, of: &[Written]) -> Option<Vec<Vec<Letter>>> {
    let mut out: Vec<Vec<Letter>> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            out.len() == i,
            meaning::all_plain(named(name), of@.take(i as int)),
            forall|k: int| 0 <= k < i ==> (#[trigger] out[k])@ == meaning::read(text_in(of@[k])->0),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof! { assert(of@.take(i + 1).last() == of@[i as int]); }
        let source = source(&of[i])?;
        let term = scan::read(source);
        if !matches!(leaf(name, &term, false), Leaf::Plain) {
            return None;
        }
        out.push(term);
        proof! {
            assert forall|k: int| 0 <= k < i + 1 implies (text_in(#[trigger] of@.take(i + 1)[k]) matches Some(source) && meaning::leaf(named(name), meaning::read(source), false) is Plain) by {
                if k < i {
                    assert(of@.take(i as int)[k] == of@.take(i + 1)[k]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    Some(out)
}

/// The bounds of a range: `*` is none.
#[verus_spec(r =>
    ensures
        views(r@) =~= meaning::bound(low, *from) + meaning::bound(high, *to),
)]
fn ends(
    low: Sign,
    from: &opentide_datadog::reading::Bound,
    high: Sign,
    to: &opentide_datadog::reading::Bound,
) -> Vec<Bound> {
    let mut out: Vec<Bound> = Vec::new();
    if !same(&from.text, "*") {
        out.push(bound(low, from));
    }
    if !same(&to.text, "*") {
        out.push(bound(high, to));
    }
    out
}

/// A bound of a comparison.
#[verus_spec(r =>
    ensures
        r.sign == sign,
        r.text@ == meaning::text_of(meaning::read(of.text@)),
)]
fn bound(sign: Sign, of: &opentide_datadog::reading::Bound) -> Bound {
    Bound {
        sign,
        text: scan::text(&scan::read(&of.text)),
        at: of.at,
    }
}

#[verus_verify]
impl Lower<'_, '_> {
    /// Whether an address of a column is in one of some networks.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, in_networks(value_of(q, name@), blocks@)),
    )]
    fn networks(
        &self,
        name: &str,
        blocks: &[String],
        places: &[ByteSpan],
        at: ByteSpan,
    ) -> Predicate {
        let field = self.field(name, at);
        let values = self.texts(blocks, places, at);
        let op = Op::Cidr;
        let how = How {
            all: false,
            every: None,
            converted: None,
            negated: false,
            missing: Truth::False,
        };
        proof_decl! { let ghost given = values@; }
        let made = tested(field, op, values, how);
        let r = self.at(made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, in_networks(value_of(q, name@), blocks@)) by {
                let v = value_of(q, name@);
                assert(worth(w, field, s, v));
                let so = in_networks(v, blocks@);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, so) by {
                    assert(says(made.formal(), p));
                    let vs = blocks@.map_values(|one: String| Value::Str(one@));
                    assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, vs[i]) by {
                        assert(worth(w, given[i], s, Value::Str(blocks@[i]@)));
                    }
                    lemma_made_so_tells(w, p, field, op, given, how, s, v, vs);
                    opentide_semantics::value::lemma_one_is_settled(column(Value::Map(q.row), name@));
                    lemma_networks(q, how, v, blocks@, vs);
                }
            }
        }
        r
    }

    /// `CIDR(field,block,…)`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::cidr_holds(q, *field, blocks@, at)),
    )]
    fn cidr(
        &self,
        field: &Field,
        blocks: &[String],
        places: &[ByteSpan],
        at: ByteSpan,
    ) -> Predicate {
        let Some(name) = target(field) else {
            return self.boxed("CIDR", Why::Closed, at);
        };
        if odd_field(field) || blocks.is_empty() {
            return self.boxed("CIDR", Why::Closed, at);
        }
        let mut texts: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= blocks.len(),
                texts.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] texts[k])@ == meaning::text_of(meaning::read(blocks@[k]@)),
                forall|k: int| 0 <= k < i ==> opentide_semantics::address::read_network((#[trigger] texts[k])@) is Some,
            decreases blocks.len() - i
        ))]
        while i < blocks.len() {
            let text = scan::text(&scan::read(&blocks[i]));
            if network(&text).is_none() {
                proof! { assert(!meaning::all_blocks(blocks@)); }
                return self.boxed("CIDR", Why::Closed, at);
            }
            texts.push(text);
            i += 1;
        }
        proof! {
            assert forall|k: int| 0 <= k < blocks@.len() implies opentide_semantics::address::read_network(meaning::text_of(meaning::read((#[trigger] blocks@[k])@))) is Some by {
                assert(texts[k]@ == meaning::text_of(meaning::read(blocks@[k]@)));
            }
        }
        let as_written = self.networks(&name, &texts, places, at);
        proof! {
            assert forall|q: Asked| #[trigger] meaning::cidr_holds(q, *field, blocks@, at) == in_networks(value_of(q, key_of(q, name@)), texts@) by {
                lemma_blocks(value_of(q, key_of(q, name@)), blocks@, texts@);
            }
        }
        let Some(lower) = other_key(&name) else {
            return as_written;
        };
        let other = self.networks(&lower, &texts, places, at);
        self.either("tag_key_case", as_written, other, at)
    }

    /// `_exists_:field` and `_missing_:field`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::exists_holds(q, missing, *value)),
    )]
    fn existence(&self, missing: bool, value: &Written) -> Predicate {
        let at = value.at;
        let Some(source) = source(value) else {
            return self.boxed("_exists_", Why::Unsupported, at);
        };
        let term = scan::grouped(&scan::read(source));
        if odd_name(&term) || !matches!(leaf(Some("_exists_"), &term, false), Leaf::Plain) {
            // Which fields that would be is in no page.
            return self.boxed("_exists_", Why::Closed, at);
        }
        let name = stored(&scan::text(&term));
        let present = self.presence(Some(&name), at);
        if !missing {
            return present;
        }
        let absent = self.not(present, at);
        let values = vec![term];
        proof! { assert(terms(values@) =~= seq![term@]); }
        let tag = self.attribute("_missing_", &values, at);
        self.either("missing_word", absent, tag, at)
    }

    /// A value of a field, `depth` connectives deep.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::value_holds(q, named(name), *of, depth as nat)),
        decreases *of, 1nat
    )]
    fn asks(&self, name: Option<&str>, of: &Written, depth: usize) -> Predicate {
        let at = of.at;
        let connective = matches!(&of.asks, Asks::Or(_) | Asks::And(_) | Asks::Not(_));
        if connective && depth >= deep() {
            return self.boxed_in(name, "group", Why::Unsupported, at);
        }
        match &of.asks {
            Asks::Or(parts) => {
                if let Some(all) = plain(name, parts) {
                    return self.matched(name, &all, at);
                }
                proof_with! {Ghost(*of)}
                let each = self.each_value(name, parts, depth + 1);
                proof_decl! { let ghost given = each@; }
                let r = self.any(each, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::value_holds(q, named(name), *of, depth as nat)) by {
                        let hold = Seq::new(parts@.len(), |i: int| meaning::value_holds(q, named(name), parts@[i], (depth + 1) as nat));
                        assert(each_when(w, given, s, hold));
                        lemma_some_value(q, named(name), parts@, (depth + 1) as nat, hold);
                    }
                }
                r
            }
            Asks::And(parts) => {
                proof_with! {Ghost(*of)}
                let each = self.each_value(name, parts, depth + 1);
                proof_decl! { let ghost given = each@; }
                let r = self.all(each, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::value_holds(q, named(name), *of, depth as nat)) by {
                        let hold = Seq::new(parts@.len(), |i: int| meaning::value_holds(q, named(name), parts@[i], (depth + 1) as nat));
                        assert(each_when(w, given, s, hold));
                        lemma_every_value(q, named(name), parts@, (depth + 1) as nat, hold);
                    }
                }
                r
            }
            Asks::Not(part) => {
                let meets = match &part.asks {
                    Asks::Term(source) | Asks::Phrase(source) => {
                        self.value(name, source, part.at, true)
                    }
                    _ => self.asks(name, part, depth + 2),
                };
                self.not(meets, at)
            }
            Asks::Comparison(sign, than) => match name {
                None => self.boxed_in(name, "comparison", Why::Closed, at),
                Some(column) => {
                    if odd_bound(&than.text) {
                        return self.boxed_in(name, "comparison", Why::Closed, at);
                    }
                    let bounds = vec![bound(*sign, than)];
                    proof! { assert(views(bounds@) =~= seq![(*sign, meaning::text_of(meaning::read(than.text@)))]); }
                    self.bounded(column, &bounds, at)
                }
            },
            Asks::Range(low, from, high, to) => {
                let Some(column) = name else {
                    return self.boxed_in(name, "range", Why::Closed, at);
                };
                if odd_end(&from.text) || odd_end(&to.text) {
                    return self.boxed_in(name, "range", Why::Closed, at);
                }
                let bounds = ends(*low, from, *high, to);
                proof! { assert(views(bounds@).len() == bounds@.len()); }
                if bounds.is_empty() {
                    self.presence(name, at)
                } else {
                    self.bounded(column, &bounds, at)
                }
            }
            Asks::Term(source) | Asks::Phrase(source) => self.value(name, source, at, false),
            Asks::Deep => self.boxed_in(name, "group", Why::Unsupported, at),
            Asks::Broken => self.boxed_in(name, "field", Why::Closed, at),
        }
    }

    /// Each value of a group.
    #[verus_spec(r =>
        with Ghost(whole): Ghost<Written>
        requires
            (whole.asks matches Asks::Or(all) && all@ == parts@) || (whole.asks matches Asks::And(all) && all@ == parts@),
        ensures
            r.len() == parts.len(),
            forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), r@[k]]
                self.fits(q, w, s) && 0 <= k < parts.len() ==> true_when(w, r@[k], s, meaning::value_holds(q, named(name), parts@[k], depth as nat)),
        decreases whole, 0nat
    )]
    fn each_value(&self, name: Option<&str>, parts: &[Written], depth: usize) -> Vec<Predicate> {
        let mut out: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                (whole.asks matches Asks::Or(all) && all@ == parts@) || (whole.asks matches Asks::And(all) && all@ == parts@),
                i <= parts.len(),
                out.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), out@[k]]
                    self.fits(q, w, s) && 0 <= k < i ==> true_when(w, out@[k], s, meaning::value_holds(q, named(name), parts@[k], depth as nat)),
            decreases parts.len() - i
        ))]
        while i < parts.len() {
            proof_decl! { let ghost before = out@; }
            let one = self.asks(name, &parts[i], depth);
            out.push(one);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), out@[k]]
                    self.fits(q, w, s) && 0 <= k < i + 1 implies true_when(w, out@[k], s, meaning::value_holds(q, named(name), parts@[k], depth as nat)) by {
                    if k < i {
                        assert(out@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        out
    }

    /// `field:value`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::clause_holds(q, *field, *value, depth as nat)),
    )]
    #[expect(
        clippy::manual_map,
        reason = "the prover has no contract for `as_deref`"
    )]
    fn field_clause(
        &self,
        field: &Field,
        value: &Written,
        depth: usize,
        at: ByteSpan,
    ) -> Predicate {
        let name = target(field);
        let word = match &name {
            Some(name) if same(name, "_exists_") => Some(false),
            Some(name) if same(name, "_missing_") => Some(true),
            _ => None,
        };
        let meets = match word {
            _ if odd_field(field) => self.boxed("field", Why::Closed, value.at),
            Some(missing) => self.existence(missing, value),
            None => {
                let name = match &name {
                    Some(name) => Some(name.as_str()),
                    None => None,
                };
                self.asks(name, value, depth)
            }
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, meets, s, named_holds(q, *field, *value, depth as nat)) by {}
        }
        if !matches!(field.kind, Kind::Quoted) {
            return meets;
        }
        let nothing = self.literal(false, at);
        let r = self.either("quoted_field", meets, nothing, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::clause_holds(q, *field, *value, depth as nat)) by {
                assert(true_when(w, meets, s, named_holds(q, *field, *value, depth as nat)));
                assert(true_when(w, nothing, s, false));
            }
        }
        r
    }

    /// A clause of a query, `depth` connectives deep.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::clause(q, *of, depth as nat)),
        decreases *of, 1nat
    )]
    pub fn clause(&self, of: &Part, depth: usize) -> Predicate {
        let at = of.at;
        let connective = matches!(&of.says, Says::Or(_) | Says::And(_) | Says::Not(_));
        if connective && depth >= deep() {
            return self.boxed("group", Why::Unsupported, at);
        }
        match &of.says {
            Says::Or(parts) => {
                proof_with! {Ghost(*of)}
                let each = self.each_clause(parts, depth + 1);
                proof_decl! { let ghost given = each@; }
                let r = self.any(each, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::clause(q, *of, depth as nat)) by {
                        let hold = Seq::new(parts@.len(), |i: int| meaning::clause(q, parts@[i], (depth + 1) as nat));
                        assert(each_when(w, given, s, hold));
                        lemma_some_clause(q, parts@, (depth + 1) as nat, hold);
                    }
                }
                r
            }
            Says::And(parts) => {
                proof_with! {Ghost(*of)}
                let each = self.each_clause(parts, depth + 1);
                proof_decl! { let ghost given = each@; }
                let r = self.all(each, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::clause(q, *of, depth as nat)) by {
                        let hold = Seq::new(parts@.len(), |i: int| meaning::clause(q, parts@[i], (depth + 1) as nat));
                        assert(each_when(w, given, s, hold));
                        lemma_every_clause(q, parts@, (depth + 1) as nat, hold);
                    }
                }
                r
            }
            Says::Not(part) => {
                let meets = match &part.says {
                    Says::Term(source) | Says::Phrase(source) => {
                        self.free(&scan::read(source), part.at, true)
                    }
                    _ => self.clause(part, depth + 2),
                };
                self.not(meets, at)
            }
            // No page says what `+` does.
            Says::Plus => self.boxed("+", Why::Closed, at),
            Says::All => self.literal(true, at),
            Says::Cidr(field, blocks, places) => self.cidr(field, blocks, places, at),
            Says::Clause(field, value) => self.field_clause(field, value, depth, at),
            Says::Term(source) | Says::Phrase(source) => self.free(&scan::read(source), at, false),
            // Without a field there is nothing to compare.
            Says::Comparison => self.boxed("comparison", Why::Closed, at),
            Says::Range => self.boxed("range", Why::Closed, at),
            Says::Deep => self.boxed("group", Why::Unsupported, at),
            Says::Broken => self.boxed("field", Why::Closed, at),
        }
    }

    /// Each clause of a connective.
    #[verus_spec(r =>
        with Ghost(whole): Ghost<Part>
        requires
            (whole.says matches Says::Or(all) && all@ == parts@) || (whole.says matches Says::And(all) && all@ == parts@),
        ensures
            r.len() == parts.len(),
            forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), r@[k]]
                self.fits(q, w, s) && 0 <= k < parts.len() ==> true_when(w, r@[k], s, meaning::clause(q, parts@[k], depth as nat)),
        decreases whole, 0nat
    )]
    fn each_clause(&self, parts: &[Part], depth: usize) -> Vec<Predicate> {
        let mut out: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                (whole.says matches Says::Or(all) && all@ == parts@) || (whole.says matches Says::And(all) && all@ == parts@),
                i <= parts.len(),
                out.len() == i,
                forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), out@[k]]
                    self.fits(q, w, s) && 0 <= k < i ==> true_when(w, out@[k], s, meaning::clause(q, parts@[k], depth as nat)),
            decreases parts.len() - i
        ))]
        while i < parts.len() {
            proof_decl! { let ghost before = out@; }
            let one = self.clause(&parts[i], depth);
            out.push(one);
            proof! {
                assert forall|q: Asked, w: World, s: Scope, k: int| #![trigger self.fits(q, w, s), out@[k]]
                    self.fits(q, w, s) && 0 <= k < i + 1 implies true_when(w, out@[k], s, meaning::clause(q, parts@[k], depth as nat)) by {
                    if k < i {
                        assert(out@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        out
    }
}

verus! {

/// `clause_holds` behind what quotes around the field do.
spec fn named_holds(q: Asked, field: Field, of: Written, depth: nat) -> bool {
    let name = field_of(field);
    if meaning::odd_field(field) {
        meaning::unsaid(q, "field"@, of.at)
    } else if name == Some("_exists_"@) {
        meaning::exists_holds(q, false, of)
    } else if name == Some("_missing_"@) {
        meaning::exists_holds(q, true, of)
    } else {
        meaning::value_holds(q, name, of, depth)
    }
}

/// Whether an address of a value is in one of some networks.
spec fn in_networks(v: Value, blocks: Seq<String>) -> bool {
    exists|i: int, j: int|
        0 <= i < listed(v).len() && 0 <= j < blocks.len() && in_network(
            #[trigger] listed(v)[i],
            Value::Str((#[trigger] blocks[j])@),
        ) is True
}

/// The networks as they are written.
proof fn lemma_blocks(v: Value, blocks: Seq<String>, texts: Seq<String>)
    requires
        texts.len() == blocks.len(),
        forall|k: int|
            0 <= k < blocks.len() ==> (#[trigger] texts[k])@ == meaning::text_of(
                meaning::read(blocks[k]@),
            ),
    ensures
        in_networks(v, texts) == exists|i: int, j: int|
            0 <= i < listed(v).len() && 0 <= j < blocks.len() && in_network(
                #[trigger] listed(v)[i],
                Value::Str(meaning::text_of(meaning::read((#[trigger] blocks[j])@))),
            ) is True,
{
    if in_networks(v, texts) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(v).len() && 0 <= j < texts.len() && in_network(
                #[trigger] listed(v)[i],
                Value::Str((#[trigger] texts[j])@),
            ) is True;
        assert(blocks[j] == blocks[j]);
    }
    if exists|i: int, j: int|
        0 <= i < listed(v).len() && 0 <= j < blocks.len() && in_network(
            #[trigger] listed(v)[i],
            Value::Str(meaning::text_of(meaning::read((#[trigger] blocks[j])@))),
        ) is True {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(v).len() && 0 <= j < blocks.len() && in_network(
                #[trigger] listed(v)[i],
                Value::Str(meaning::text_of(meaning::read((#[trigger] blocks[j])@))),
            ) is True;
        assert(texts[j]@ == meaning::text_of(meaning::read(blocks[j]@)));
    }
}

/// The usual test of an address.
proof fn lemma_networks(q: Asked, how: How, v: Value, blocks: Seq<String>, given: Seq<Value>)
    requires
        one(v) == v,
        given == blocks.map_values(|one: String| Value::Str(one@)),
        how == (How {
            all: false,
            every: None,
            converted: None,
            negated: false,
            missing: Truth::False,
        }),
    ensures
        passes(q.env, q.own, means::Op::Cidr, Case::Exact, how, v, given) == in_networks(v, blocks),
{
    hide(in_network);
    lemma_compared(given);
    let of = listed(v);
    let op = means::Op::Cidr;
    assert forall|i: int, j: int|
        0 <= i < of.len() && 0 <= j < given.len() implies #[trigger] decided(
        q.env,
        q.own,
        op,
        Case::Exact,
        None,
        of[i],
        given[j],
        true,
    ) == (in_network(of[i], Value::Str(blocks[j]@)) is True) by {
        lemma_network(of[i], Value::Str(blocks[j]@));
    }
    assert forall|i: int| 0 <= i < of.len() implies beside(
        q.env,
        q.own,
        op,
        Case::Exact,
        None,
        #[trigger] of[i],
        given,
        true,
        false,
    ) == (exists|j: int|
        0 <= j < blocks.len() && in_network(
            of[i],
            Value::Str((#[trigger] blocks[j])@),
        ) is True) by {
        if exists|j: int|
            0 <= j < blocks.len() && in_network(
                of[i],
                Value::Str((#[trigger] blocks[j])@),
            ) is True {
            let j = choose|j: int|
                0 <= j < blocks.len() && in_network(
                    of[i],
                    Value::Str((#[trigger] blocks[j])@),
                ) is True;
            assert(decided(q.env, q.own, op, Case::Exact, None, of[i], given[j], true));
        }
    }
    if in_networks(v, blocks) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(v).len() && 0 <= j < blocks.len() && in_network(
                #[trigger] listed(v)[i],
                Value::Str((#[trigger] blocks[j])@),
            ) is True;
        assert(beside(q.env, q.own, op, Case::Exact, None, of[i], given, true, false));
        lemma_network(of[i], Value::Str(blocks[j]@));
    }
}

/// Only an address or a text is in a network, and it is read of what a list of
/// one has.
proof fn lemma_network(a: Value, b: Value)
    ensures
        in_network(one(a), one(b)) == in_network(a, b),
        in_network(a, b) is True ==> !(one(a) is Missing) && !(one(a) is List),
{
    opentide_semantics::value::lemma_one_is_settled(a);
    opentide_semantics::value::lemma_one_is_settled(b);
}

/// One of the values of a group.
proof fn lemma_some_value(
    q: Asked,
    name: Option<Text>,
    parts: Seq<Written>,
    depth: nat,
    hold: Seq<bool>,
)
    requires
        hold == Seq::new(parts.len(), |i: int| meaning::value_holds(q, name, parts[i], depth)),
    ensures
        (exists|i: int| 0 <= i < hold.len() && hold[i]) == (exists|i: int|
            0 <= i < parts.len() && meaning::value_holds(q, name, #[trigger] parts[i], depth)),
{
    if exists|i: int|
        0 <= i < parts.len() && meaning::value_holds(q, name, #[trigger] parts[i], depth) {
        let i = choose|i: int|
            0 <= i < parts.len() && meaning::value_holds(q, name, #[trigger] parts[i], depth);
        assert(hold[i]);
    }
}

/// All of them.
proof fn lemma_every_value(
    q: Asked,
    name: Option<Text>,
    parts: Seq<Written>,
    depth: nat,
    hold: Seq<bool>,
)
    requires
        hold == Seq::new(parts.len(), |i: int| meaning::value_holds(q, name, parts[i], depth)),
    ensures
        (forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (forall|i: int|
            0 <= i < parts.len() ==> meaning::value_holds(q, name, #[trigger] parts[i], depth)),
{
    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
        assert forall|i: int| 0 <= i < parts.len() implies meaning::value_holds(
            q,
            name,
            #[trigger] parts[i],
            depth,
        ) by {
            assert(hold[i]);
        }
    }
}

/// One of the clauses of a connective.
proof fn lemma_some_clause(q: Asked, parts: Seq<Part>, depth: nat, hold: Seq<bool>)
    requires
        hold == Seq::new(parts.len(), |i: int| meaning::clause(q, parts[i], depth)),
    ensures
        (exists|i: int| 0 <= i < hold.len() && hold[i]) == (exists|i: int|
            0 <= i < parts.len() && meaning::clause(q, #[trigger] parts[i], depth)),
{
    if exists|i: int| 0 <= i < parts.len() && meaning::clause(q, #[trigger] parts[i], depth) {
        let i = choose|i: int|
            0 <= i < parts.len() && meaning::clause(q, #[trigger] parts[i], depth);
        assert(hold[i]);
    }
}

/// All of them.
proof fn lemma_every_clause(q: Asked, parts: Seq<Part>, depth: nat, hold: Seq<bool>)
    requires
        hold == Seq::new(parts.len(), |i: int| meaning::clause(q, parts[i], depth)),
    ensures
        (forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (forall|i: int|
            0 <= i < parts.len() ==> meaning::clause(q, #[trigger] parts[i], depth)),
{
    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
        assert forall|i: int| 0 <= i < parts.len() implies meaning::clause(
            q,
            #[trigger] parts[i],
            depth,
        ) by {
            assert(hold[i]);
        }
    }
}

} // verus!
