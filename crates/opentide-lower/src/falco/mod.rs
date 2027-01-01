//! Falco's rule condition, the language of Falco and Sysdig Secure rules, as a
//! module of the detection MIR.
//!
//! The tree is libsinsp's own AST of the condition with the items of its lists
//! in the places of their names ([`opentide_falco::condition_with`]), so what is
//! lowered is what Falco would compile. A condition asks something of one event:
//! the module is a filter over the event source. [`Definitions`] holds what the
//! rule gives beside its condition.
//!
//! What is proved: `lower` makes a module that gives an event of the rule's
//! source exactly when the rule may alert on it, as `meaning` defines that, for
//! every condition, event and answer of the host. That holds for every rule
//! within the limits of `limit.rs` whose module is as drafted
//! (`Lowered::as_drafted`) and has no regular expression left unread.
//! `excepted` says the same of each exception that deploy adds, where those are
//! within the limits.
//!
//! The text of the lists has a limit too: `opentide-falco` does not read a
//! condition that they make too long, and `meaning` has none there either
//! (`condition_in`).
//!
//! The theorem says nothing of a condition that `lower` refuses, of a module
//! that was mended or given up, and of a rule past a limit. What is past a
//! limit is a box, named `condition` where the rule is too deep, else after the
//! macro or the transformer.
//! `docs/internal/proofs.md` lists what it trusts.

mod asked;
mod compare;
mod constant;
mod exception;
#[cfg(verus_keep_ghost)]
pub(crate) mod excluded;
mod field;
#[cfg(verus_keep_ghost)]
mod fnmatch;
#[cfg(verus_keep_ghost)]
pub mod found;
#[cfg(verus_keep_ghost)]
mod globbed;
mod host;
#[cfg(verus_keep_ghost)]
mod limit;
mod list;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod number;
mod operator;
mod part;
mod pattern;
#[cfg(verus_keep_ghost)]
pub mod posix;
#[cfg(verus_keep_ghost)]
mod sift;
mod stand;

use std::collections::BTreeMap;
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_falco::catalog::Catalog;
pub use opentide_falco::exceptions::{Exception, Item, Strs};
use opentide_falco::expr::{Expr, Span};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::member;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth as Said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text as Word, Value};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, lemma_dressed_plan, says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session, is_among};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    May, all_of, any_of, comes_to, decided, drawn, in_order, joined_all, joined_any,
    lemma_all_comes, lemma_any_comes, lemma_not_comes, lemma_settle_comes, lemma_wider, not_of,
    settle_of, turned as turned_fate,
};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_each, lemma_text_worth};
#[cfg(verus_keep_ghost)]
use crate::words::Clock;

#[cfg(verus_keep_ghost)]
use compare::told;
use exception::written;
#[cfg(verus_keep_ghost)]
use field::beyond;
use field::{Cannot, Kind};
#[cfg(verus_keep_ghost)]
use host::{all_argued, comes, lemma_comes_wider, out};
#[cfg(verus_keep_ghost)]
use limit::{
    all_expand, condition_expands, exception_expands, exception_past, exceptions_within,
    expansions, lemma_bare, lemma_some_expand, name_expands, name_height, name_lowerable, past,
    within_limits, writes_not_twice,
};
#[cfg(verus_keep_ghost)]
use meaning::{
    Asked, Room, all_stay_apart, by_anything, comparison, condition_in, event, exception_text,
    existence, host_says, macro_text, may, may_added, may_alert, may_except, may_meet, may_pass,
    may_say, plain_lists, source_of, stays_whole,
};
use number::letters;
use part::Written;
#[cfg(verus_keep_ghost)]
use part::{lemma_may_part, lemma_some_total, may_join, may_part, measured, total, turns};
#[cfg(verus_keep_ghost)]
use sift::{Either, both, lemma_one_filter, lemma_sifts_twice, lemma_sifts_wider, sifts};
use stand::Place;
#[cfg(verus_keep_ghost)]
use stand::speaks_of;

/// How many levels of predicates a condition and the macros in it may make before
/// the rest is a box. A module may nest 64 deep, terms within these included, and
/// checking one recurses for each level.
#[verus_verify]
const MAX_NEST: usize = 20;

/// How many macros one condition may expand. Macros that call each other twice
/// double with each level.
#[verus_verify]
const MAX_EXPANSIONS: usize = 2_000;

/// What a rule gives beside its condition.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Definitions {
    /// The event source: `syscall`, or a plugin's.
    pub source: String,
    /// The macros by name: the text of each one's condition.
    pub macros: BTreeMap<String, String>,
    /// The lists, in the order they are defined, with their items as they are
    /// written, which may name other lists. A name that comes again replaces
    /// the list's items and keeps its place, as Falco's loader reads it: an
    /// appended list is given once more with all its items. The default rules'
    /// lists are loaded before them.
    pub lists: Vec<(String, Vec<String>)>,
    /// The rule's exceptions.
    pub exceptions: Vec<Exception>,
    /// The condition a fragment is appended to: a text that starts with `and`
    /// or `or`.
    pub appends_to: Option<String>,
    /// Whether a name that is not above may be one of Falco's default rules'
    /// macros or lists, which Falco loads before a user's rules.
    pub default_rules: bool,
    /// Whether no macro or list is missing above. A bare name after `in` that no
    /// list has is then the text it is, as Falco reads it; else it may be a list
    /// that nobody gave, and is a box.
    pub complete: bool,
}

impl Default for Definitions {
    fn default() -> Self {
        Self {
            source: "syscall".to_owned(),
            macros: BTreeMap::new(),
            lists: Vec::new(),
            exceptions: Vec::new(),
            appends_to: None,
            default_rules: true,
            complete: false,
        }
    }
}

/// The profile of the language.
///
/// # Errors
///
/// What is wrong with its text.
// unproved(library): std reads it when it is first asked for
#[verus_verify(external_body)]
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
        Profile::read(&[opentide_dataset::text!(
            "data/catalogs/falco/mir/profile.toml"
        )])
    });
    PROFILE.as_ref()
}

/// Lowers a condition.
///
/// # Errors
///
/// When the text is empty, when libsinsp would not read it, or when it is too
/// long to say places in.
#[verus_spec(r =>
    ensures
        // It refuses a text that is blank or does not parse, and any text where
        // the profile is wrong. `Long` is the error of a text of which there is no
        // module to say places in; no length is claimed of it.
        r matches Err(why) ==> {
            ||| why is Empty && trimmed(query@).len() == 0
            ||| condition_in(*definitions, query@) is None
            ||| why is Long
            ||| why matches Refused::Syntax(None, _)
        },
        trimmed(query@).len() == 0 ==> r is Err,
        condition_in(*definitions, query@) is None ==> r is Err,
        r matches Ok(it) ==> within_the_limits(*definitions, query@) && it.as_drafted && it.unread@.len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& alerts_as(it.module@.plans["main"@], *definitions, query@)
        },
)]
pub fn lower(query: &str, definitions: &Definitions) -> Result<Lowered, Refused> {
    let profile = match profile() {
        Ok(profile) => profile,
        Err(wrong) => return Err(Refused::Syntax(None, wrong.0.clone())),
    };
    if query.trim().is_empty() {
        return Err(Refused::Empty);
    }
    let lists = listed(definitions);
    let (ast, shift, read) = parsed(&lists, query)?;
    let session = Session::new(profile, query);
    match alerting(session, definitions, lists, query, (&ast, shift, read)) {
        Ok((made, _)) => Ok(made),
        Err(why) => Err(why),
    }
}

verus! {

/// Whether a rule is within every limit of this lowering (`limit.rs`).
pub closed spec fn within_the_limits(d: Definitions, query: Word) -> bool {
    within_limits(d, query)
}

/// Whether a plan gives the events of a rule's source that the rule may alert on.
pub closed spec fn alerts_as(p: means::Plan, d: Definitions, query: Word) -> bool {
    gives(p, d, query)
}

} // verus!

/// The module of a rule whose condition is read, and whether a part of the rule
/// is past a limit of this lowering.
#[verus_spec(r =>
    requires
        lists_of(lists) == *definitions,
        condition_in(*definitions, query@) == Some((*ast, shift as nat)),
        session.named().len() == 0,
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok((it, cut)) ==> within_limits(*definitions, query@) ==> !cut,
        r matches Ok((it, cut)) ==> within_limits(*definitions, query@) && it.as_drafted && it.unread@.len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& gives(it.module@.plans["main"@], *definitions, query@)
        },
)]
#[expect(clippy::too_many_lines, reason = "much of it is the proof")]
fn alerting(
    session: Session<'_>,
    definitions: &Definitions,
    lists: Listed,
    query: &str,
    (ast, shift, read): (&Expr, usize, Vec<String>),
) -> Result<(Lowered, bool), Refused> {
    let joined = read_apart(definitions, &lists);
    let whole = shift == 0 || stands_alone(definitions, &lists, query);
    let mut work = Work::new(session, definitions, lists);
    proof_decl! { let ghost (new, d) = (work, *definitions); }
    let text = Text::new(query, shift);
    let all = ByteSpan {
        start: 0,
        end: query.len(),
    };
    let condition = if let Some(name) = joined {
        work.read_lists(read);
        let r = work.of_row(name, Why::Unsupported, all);
        proof! { assert(comes_so(r, d, 0, of_host(name@))); }
        r
    } else if whole {
        let whole = Written::of(ast, text, 0);
        work.outline(&whole, text);
        proof_decl! { let ghost within = views(work.expanding@); }
        let r = work.predicate(&whole, text, 0);
        proof! {
            lemma_bare(d, *ast, within);
            assert(within =~= Seq::<Word>::empty());
            if !work.cut {
                let had = of_tree(page(text), *whole.of, whole.nots@.len(), within);
                assert forall|q: Asked, room: Room, b: bool| q.rule == d && fits(room, 0) && #[trigger] had(q, room, b)
                    implies of_condition(query@)(q, room, b) by {
                    lemma_may_part(q, page(text), whole, *ast, b, within, room);
                }
                lemma_more(r, d, 0, had, 0, of_condition(query@));
            }
        }
        work.read_lists(read);
        r
    } else {
        // Falco joins the texts, so an `or` of the first would take in what the
        // fragment joins with `and`.
        let why = if definitions.appends_to.is_some() {
            Why::Unsupported
        } else {
            Why::Unresolved
        };
        let r = work.of_row("tuned_rule_condition", why, all);
        proof! {
            assert(comes_so(r, d, 0, of_host("tuned_rule_condition"@)));
            lemma_more(r, d, 0, of_host("tuned_rule_condition"@), 0, of_condition(query@));
        }
        r
    };
    proof_decl! { let ghost first = condition; }
    proof! {
        if within_limits(d, query@) {
            assert(!work.cut);
            assert(work.expansions <= condition_expands(d, query@));
        }
    }
    let source = vec![definitions.source.clone()];
    proof! { assert(source@.map_values(|n: String| n@) =~= seq![source_of(d)]); }
    let from = Plan::source(&source);
    let from_at = from.at(all, &[]);
    let sifted = from_at.filter(condition);
    let plan = sifted.at(all, &[]);
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) implies is_first(p, first, d) by {
            lemma_dressed_plan(plan.formal(), sifted.formal(), p);
            let input = *p->Filter_input;
            assert(says_plan(from_at.formal(), input));
            lemma_dressed_plan(from_at.formal(), from.formal(), input);
        }
    }
    let but = match joined {
        Some(_) => None,
        None => work.no_exception(all),
    };
    proof_decl! { let ghost second = but; }
    proof! { assert(within_limits(d, query@) ==> !work.cut); }
    let main = match but {
        None => plan,
        Some(but) => {
            let both = plan.filter_by_rule(but);
            let r = both.at(all, &[]);
            proof! {
                assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies
                    (p matches means::Plan::Filter { input, condition: not } && says(second->0.formal(), not) && is_first(*input, first, d)) by {
                    lemma_dressed_plan(r.formal(), both.formal(), p);
                }
            }
            r
        }
    };
    let cut = work.cut;
    proof_decl! { let ghost (named, it) = (work.session.named(), main.formal()); }
    match work.session.finish_boxing(main) {
        Ok(of) => {
            proof! {
                if !cut && of.as_drafted && of.unread@.len() == 0 {
                    assert(named.push(("main"@, it)) =~= seq![("main"@, it)]);
                    lemma_member_of_one("main"@, it);
                    assert(of.module@.plans.dom().contains("main"@));
                    let p = of.module@.plans["main"@];
                    assert(says_plan(it, p));
                    match joined {
                        Some(name) => lemma_gives_box(p, first, name@, d, query@),
                        None => lemma_gives(p, first, second, d, query@),
                    }
                }
            }
            Ok((of, cut))
        }
        Err(why) => Err(why),
    }
}

/// Whether each of some exceptions holds for an event of a rule. They are not of its
/// text, so what this makes has a place in none.
///
/// # Errors
///
/// The profile's.
#[verus_spec(r =>
    ensures
        r matches Ok(made) ==> each_of(made@, exceptions@, *definitions),
)]
pub(crate) fn excepted(
    exceptions: &[&Exception],
    definitions: &Definitions,
) -> Result<Vec<Option<Predicate>>, String> {
    match of_no_text() {
        Ok(session) => Ok(each_excepted(session, exceptions, definitions).0),
        Err(why) => Err(why),
    }
}

/// A session of no text, for what has a place in none.
// unproved(library): it reads the profile
#[verus_verify(external_body)]
fn of_no_text() -> Result<Session<'static>, String> {
    let profile = profile().map_err(|wrong| wrong.0.clone())?;
    Ok(Session::new(profile, ""))
}

/// Each of some exceptions as a predicate, `None` for one that says nothing,
/// and whether a part of them is past a limit of this lowering.
#[verus_spec(r =>
    ensures
        exceptions_within(*definitions, all_of_them(exceptions@), 0) ==> !r.1,
        r.0@.len() == exceptions@.len(),
        forall|i: int| 0 <= i < r.0@.len() && (#[trigger] r.0@[i]) is None ==>
            exception_text(*exceptions@[i]) is Nothing,
        !r.1 ==> forall|i: int| 0 <= i < r.0@.len() && (#[trigger] r.0@[i]) is Some ==>
            comes_so(r.0@[i]->0, *definitions, 0, of_added(*exceptions@[i])),
)]
fn each_excepted(
    session: Session<'_>,
    exceptions: &[&Exception],
    definitions: &Definitions,
) -> (Vec<Option<Predicate>>, bool) {
    let mut work = Work::new(session, definitions, listed(definitions));
    let plain = lists_are_plain(definitions);
    let nowhere = ByteSpan { start: 0, end: 0 };
    let mut made: Vec<Option<Predicate>> = Vec::with_capacity(exceptions.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= exceptions@.len(),
            made@.len() == i,
            *work.definitions == *definitions,
            plain == plain_lists(*definitions),
            views(work.expanding@).len() == 0,
            work.cut ==> !exceptions_within(*definitions, all_of_them(exceptions@), 0),
            !work.cut ==> work.expansions <= all_expand(*definitions, all_of_them(exceptions@).take(i as int)),
            forall|k: int| 0 <= k < i && (#[trigger] made@[k]) is None ==>
                exception_text(*exceptions@[k]) is Nothing,
            !work.cut ==> forall|k: int| 0 <= k < i && (#[trigger] made@[k]) is Some ==>
                comes_so(made@[k]->0, *definitions, 0, of_added(*exceptions@[k])),
        decreases exceptions@.len() - i
    ))]
    while i < exceptions.len() {
        proof! { use_type_invariant(&work); }
        let joined = if !plain {
            Some("lists")
        } else if !stays_apart(&work.lists, exceptions[i]) {
            Some("exceptions")
        } else {
            None
        };
        let made_of = match joined {
            Some(name) => {
                if matches!(written(exceptions[i]), Ok(None)) {
                    None
                } else {
                    let r = work.of_row(name, Why::Unsupported, nowhere);
                    proof! {
                        assert(comes_so(r, *definitions, 0, of_host(name@)));
                        lemma_more(r, *definitions, 0, of_host(name@), 0, of_added(*exceptions@[i as int]));
                    }
                    Some(r)
                }
            }
            None => {
                let r = work.exception(exceptions[i], nowhere);
                proof! {
                    if !work.cut && r is Some {
                        lemma_more(r->0, *definitions, 0, of_exception(*exceptions@[i as int], false), 0, of_added(*exceptions@[i as int]));
                    }
                }
                r
            }
        };
        let one = match made_of {
            Some(of) => {
                proof_decl! { let ghost inner = of; }
                let settled = Predicate::settle(of);
                proof! {
                    if !work.cut {
                        lemma_settled_so(settled, inner, *definitions, of_added(*exceptions@[i as int]));
                    }
                }
                Some(settled)
            }
            None => None,
        };
        proof! {
            let of = all_of_them(exceptions@);
            lemma_some_expand(*definitions, of, i + 1);
            assert(of.take(i + 1).drop_last() =~= of.take(i as int));
            assert(of.take(i + 1).last() == *exceptions@[i as int]);
            assert(of[i as int] == *exceptions@[i as int]);
        }
        made.push(one);
        i += 1;
    }
    (made, work.cut)
}

/// A text that spans are into, and how far on the spans are.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy)]
#[expect(clippy::struct_field_names, reason = "a text is what spans are into")]
struct Text<'t> {
    text: &'t str,
    shift: usize,
    /// Whether it writes `not not` ([`limit`]).
    twice: bool,
}

verus! {

#[expect(
    clippy::elidable_lifetime_names,
    reason = "the prover asks a type invariant for the name"
)]
impl<'t> Text<'t> {
    #[verifier::type_invariant]
    spec fn counted(self) -> bool {
        self.twice == writes_not_twice(self.text@)
    }
}

} // verus!

#[verus_verify]
impl<'t> Text<'t> {
    #[verus_spec(r =>
        ensures
            r.text == text,
            r.shift == shift,
    )]
    fn new(text: &'t str, shift: usize) -> Self {
        Self {
            text,
            shift,
            twice: writes_twice(text),
        }
    }
}

/// Whether a text writes `not not`.
#[verus_spec(r =>
    ensures
        r == writes_not_twice(text@),
)]
fn writes_twice(text: &str) -> bool {
    let all = letters(text);
    let mut i = 0;
    let mut quote: Option<char> = None;
    let mut pending = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == text@,
            quote is Some ==> i > 0,
            writes_not_twice(text@) == limit::twice_from(all@, i as int, quote, pending),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        let c = all[i];
        if let Some(mark) = quote {
            if c == mark && all[i - 1] != '\\' {
                quote = None;
            }
            pending = false;
            i += 1;
        } else if c == '"' || c == '\'' {
            quote = Some(c);
            pending = false;
            i += 1;
        } else if all.len() - i > 3
            && c == 'n'
            && all[i + 1] == 'o'
            && all[i + 2] == 't'
            && (is_blank(all[i + 3]) || all[i + 3] == '(')
        {
            if pending {
                return true;
            }
            pending = is_blank(all[i + 3]);
            i += 3;
        } else {
            pending = pending && is_blank(c);
            i += 1;
        }
    }
    false
}

/// Whether a character is a blank as C counts them.
#[verus_spec(r =>
    ensures
        r == meaning::is_blank(c),
)]
fn is_blank(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r' | '\u{b}' | '\u{c}')
}

impl<'t> Text<'t> {
    /// Where a part of the tree is in the text, without the blanks around it.
    fn span(self, of: Span) -> ByteSpan {
        let len = self.text.len();
        let end = self
            .text
            .floor_char_boundary(of.end.saturating_sub(self.shift).min(len));
        let start = self
            .text
            .floor_char_boundary(of.start.saturating_sub(self.shift).min(end));
        let part = self.part(ByteSpan::new(start, end));
        let blank = |c: char| c.is_ascii_whitespace() || c == '\u{8}';
        let start = start + (part.len() - part.trim_start_matches(blank).len());
        let rest = self.part(ByteSpan::new(start, end));
        let end = start + rest.trim_end_matches(blank).len();
        ByteSpan::new(start, end)
    }

    /// The text of a place.
    fn part(self, at: ByteSpan) -> &'t str {
        self.text.get(at.start..at.end).unwrap_or_default()
    }
}

verus! {

/// Whether these are each of some exceptions of a rule as Falco reads it, `None`
/// for one that says nothing.
pub(crate) closed spec fn each_of(
    made: Seq<Option<Predicate>>,
    exceptions: Seq<&Exception>,
    d: Definitions,
) -> bool {
    &&& made.len() == exceptions.len()
    &&& forall|i: int|
        0 <= i < made.len() && (#[trigger] made[i]) is None ==> exception_text(*exceptions[i]) is Nothing
    &&& exceptions_within(d, all_of_them(exceptions), 0) ==> forall|i: int|
        0 <= i < made.len() && (#[trigger] made[i]) is Some ==> comes_so(
            made[i]->0,
            d,
            0,
            of_added(*exceptions[i]),
        )
}

/// The exceptions of some references to them.
spec fn all_of_them(of: Seq<&Exception>) -> Seq<Exception> {
    of.map_values(|one: &Exception| *one)
}

/// Whether some parts that are joined, `depth` levels deep and after `before`
/// expansions, are past a limit.
spec fn past_parts(
    d: Definitions,
    text: Word,
    parts: Seq<Written<'_>>,
    depth: nat,
    before: nat,
    within: Seq<Word>,
) -> bool {
    ||| before + total(d, parts, within) > MAX_EXPANSIONS
    ||| exists|i: int|
        0 <= i < parts.len() && #[trigger] past(
            d,
            text,
            *parts[i].of,
            (depth + 2 * parts[i].nots@.len()) as nat,
            0,
            within,
        )
}

/// A chain is past a limit where its parts, a level down, are.
proof fn lemma_past_joined(
    d: Definitions,
    text: Word,
    of: Expr,
    parts: Seq<Written<'_>>,
    depth: nat,
    before: nat,
    within: Seq<Word>,
)
    requires
        of is And || of is Or,
        measured(d, within, of, parts, writes_not_twice(text)),
        past_parts(d, text, parts, depth + 1, before, within),
    ensures
        past(d, text, of, depth, before, within),
{
    if before + total(d, parts, within) <= MAX_EXPANSIONS {
        let i = choose|i: int|
            0 <= i < parts.len() && #[trigger] past(
                d,
                text,
                *parts[i].of,
                (depth + 1 + 2 * parts[i].nots@.len()) as nat,
                0,
                within,
            );
        lemma_some_total(d, parts, i + 1, within);
        assert(parts.take(i + 1).drop_last() =~= parts.take(i));
        assert(parts.take(i + 1).last() == parts[i]);
    }
}

/// The page the meaning speaks of.
spec fn page(of: Text<'_>) -> meaning::Page {
    meaning::Page { text: of.text@, shift: of.shift as nat }
}

} // verus!

#[verus_verify]
impl<'t> Text<'t> {
    /// The text of a part of the tree.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r@ == meaning::wording(page(self), of),
    )]
    fn of(self, of: Span) -> &'t str {
        self.part(self.span(of))
    }

    /// The text of a place, for a part that nothing is said of.
    #[verus_verify(external_body)]
    fn at(self, at: ByteSpan) -> &'t str {
        self.part(at)
    }
}

/// A condition at work.
#[verus_verify]
struct Work<'q> {
    session: Session<'q>,
    definitions: &'q Definitions,
    /// The lists of those definitions, loaded.
    lists: Listed,
    /// The macros it is in.
    expanding: Vec<String>,
    expansions: usize,
    /// Whether a part is past a limit of this lowering, and says nothing.
    cut: bool,
}

verus! {

/// The definitions whose lists these are.
#[cfg(verus_keep_ghost)]
uninterp spec fn lists_of(lists: Listed) -> Definitions;

/// What a part of a condition may come to: true, false, or either.
#[cfg(verus_keep_ghost)]
type Part = spec_fn(Asked, Room, bool) -> bool;

/// How deep the macros of a rule may nest for this lowering, from
/// a part that is this deep in the module on.
spec fn fits(room: Room, depth: nat) -> bool {
    room.macros + depth >= MAX_NEST
}

/// Whether a predicate comes for every event to what a part of a rule's
/// condition may.
spec fn comes_so(r: Predicate, d: Definitions, depth: nat, may: Part) -> bool {
    forall|q: Asked, w: World, at: Scope, room: Room|
        #![trigger speaks_of(q, w, at), fits(room, depth)]
        speaks_of(q, w, at) && q.rule == d && fits(room, depth) ==> comes(
            w,
            r,
            at,
            |b: bool| may(q, room, b),
        )
}

/// A part of the tree, with so many `not`s before it.
spec fn of_tree(page: meaning::Page, e: Expr, nots: nat, within: Seq<Word>) -> Part {
    |q: Asked, room: Room, b: bool| may(q, page, e, b != turns(nots), within, room)
}

/// Some parts that are joined.
spec fn of_join(
    page: meaning::Page,
    parts: Seq<Written<'_>>,
    all: bool,
    within: Seq<Word>,
) -> Part {
    |q: Asked, room: Room, b: bool| may_join(q, page, parts, all, b, within, room)
}

/// What the name of a macro may come to: what [`meaning::may`] says of it.
spec fn of_name(name: Word, within: Seq<Word>) -> Part {
    |q: Asked, room: Room, b: bool|
        match macro_text(q.rule, name) {
            None => host_says(q, by_anything(name), seq![event(q)], b),
            Some(text) => within.contains(name) || match condition_in(q.rule, text) {
                Some((of, shift)) if shift == 0 => room.macros > 0 && may(
                    q,
                    meaning::Page { text, shift: 0 },
                    of,
                    b,
                    within.push(name),
                    Room { macros: (room.macros - 1) as nat },
                ),
                _ => true,
            },
        }
}

/// The condition of a rule.
spec fn of_condition(text: Word) -> Part {
    |q: Asked, room: Room, b: bool| may_meet(q, text, b, room)
}

/// That none of the first so many exceptions of a rule holds.
spec fn of_no_exception(n: nat) -> Part {
    |q: Asked, room: Room, b: bool| may_pass(q, n, b, room)
}

/// An exception, or that it does not hold.
spec fn of_exception(of: Exception, not: bool) -> Part {
    |q: Asked, room: Room, b: bool| may_except(q, of, b != not, room)
}

/// An exception that deploy adds.
spec fn of_added(of: Exception) -> Part {
    |q: Asked, room: Room, b: bool| may_added(q, of, b, room)
}

/// What only the host can answer of an event.
spec fn of_host(name: Word) -> Part {
    |q: Asked, room: Room, b: bool| host_says(q, by_anything(name), seq![event(q)], b)
}

/// Anything.
spec fn of_any() -> Part {
    |q: Asked, room: Room, b: bool| true
}

/// What comes to less may come to more, also deeper in a condition.
proof fn lemma_more(r: Predicate, d: Definitions, depth: nat, may: Part, less: nat, more: Part)
    requires
        comes_so(r, d, depth, may),
        less <= depth,
        forall|q: Asked, room: Room, b: bool|
            q.rule == d && fits(room, less) && #[trigger] may(q, room, b) ==> more(q, room, b),
    ensures
        comes_so(r, d, less, more),
{
    assert forall|q: Asked, w: World, at: Scope, room: Room|
        #![trigger speaks_of(q, w, at), fits(room, less)]
        speaks_of(q, w, at) && q.rule == d && fits(room, less) implies comes(
        w,
        r,
        at,
        |b: bool| more(q, room, b),
    ) by {
        assert(fits(room, depth));
        lemma_comes_wider(w, r, at, |b: bool| may(q, room, b), |b: bool| more(q, room, b));
    }
}

/// `not` of what is settled comes to the other.
proof fn lemma_negated(
    r: Predicate,
    settled: Predicate,
    of: Predicate,
    w: World,
    at: Scope,
    may: spec_fn(bool) -> bool,
    turned: spec_fn(bool) -> bool,
)
    requires
        comes(w, of, at, may),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                of.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                settled.formal(),
                *q,
            )),
        forall|b: bool| #[trigger] may(b) ==> turned(!b),
    ensures
        comes(w, r, at, turned),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        out(turned),
    ) by {
        let middle = *p->Not_0;
        assert(says(settled.formal(), middle));
        let inner = *middle->Settle_0;
        assert(says(of.formal(), inner));
        lemma_settle_comes(w, inner, at, out(may));
        assert(means::Predicate::Settle(Box::new(inner)) == middle);
        lemma_not_comes(w, middle, at, settle_of(out(may)));
        assert(means::Predicate::Not(Box::new(middle)) == p);
        let had = not_of(settle_of(out(may)));
        assert forall|f: Fate<Said>| #[trigger] had(f) implies out(turned)(f) by {
            let g = choose|g: Fate<Said>| #[trigger] settle_of(out(may))(g) && f == turned_fate(g);
            let h = choose|h: Fate<Said>| #[trigger] out(may)(h) && g == decided(h);
            assert(may(h->Ok_0 is True));
        }
        lemma_wider(w, p, at, had, out(turned));
    }
}

/// `settle` changes nothing of what is true or not.
proof fn lemma_settled(r: Predicate, of: Predicate, w: World, at: Scope, may: spec_fn(bool) -> bool)
    requires
        comes(w, of, at, may),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                of.formal(),
                *q,
            )),
    ensures
        comes(w, r, at, may),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        out(may),
    ) by {
        let inner = *p->Settle_0;
        assert(says(of.formal(), inner));
        lemma_settle_comes(w, inner, at, out(may));
        assert(means::Predicate::Settle(Box::new(inner)) == p);
        let had = settle_of(out(may));
        assert forall|f: Fate<Said>| #[trigger] had(f) implies out(may)(f) by {
            let h = choose|h: Fate<Said>| #[trigger] out(may)(h) && f == decided(h);
            assert(may(h->Ok_0 is True));
        }
        lemma_wider(w, p, at, had, out(may));
    }
}

/// `settle` of what comes to something comes to it too.
proof fn lemma_settled_so(r: Predicate, of: Predicate, d: Definitions, may: Part)
    requires
        comes_so(of, d, 0, may),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                of.formal(),
                *q,
            )),
    ensures
        comes_so(r, d, 0, may),
{
    assert forall|q: Asked, w: World, at: Scope, room: Room|
        #![trigger speaks_of(q, w, at), fits(room, 0)]
        speaks_of(q, w, at) && q.rule == d && fits(room, 0) implies comes(
        w,
        r,
        at,
        |b: bool| may(q, room, b),
    ) by {
        assert(comes(w, of, at, |b: bool| may(q, room, b)));
        lemma_settled(r, of, w, at, |b: bool| may(q, room, b));
    }
}

/// What some that are joined come to, by what each of them may.
spec fn joined(each: Seq<spec_fn(bool) -> bool>, all: bool) -> spec_fn(bool) -> bool {
    |b: bool|
        if b == all {
            forall|i: int| 0 <= i < each.len() ==> (#[trigger] each[i])(b)
        } else {
            exists|i: int| 0 <= i < each.len() && (#[trigger] each[i])(b)
        }
}

/// `all` or `any` of some comes to what they are joined to.
proof fn lemma_joined(
    r: Predicate,
    of: Seq<Predicate>,
    all: bool,
    w: World,
    at: Scope,
    may: Seq<spec_fn(bool) -> bool>,
)
    requires
        of.len() == may.len(),
        forall|i: int| 0 <= i < of.len() ==> comes(w, #[trigger] of[i], at, may[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> if all {
                p matches means::Predicate::All(ps) && each_says(of, ps)
            } else {
                p matches means::Predicate::Any(ps) && each_says(of, ps)
            },
    ensures
        comes(w, r, at, joined(may, all)),
{
    let mays = may.map_values(|m: spec_fn(bool) -> bool| out(m));
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        out(joined(may, all)),
    ) by {
        let ps = if all {
            p->All_0
        } else {
            p->Any_0
        };
        assert(each_says(of, ps));
        assert forall|i: int| 0 <= i < ps.len() implies comes_to(
            w,
            #[trigger] ps[i],
            at,
            mays[i],
        ) by {
            assert(says(of[i].formal(), ps[i]));
            assert(comes(w, of[i], at, may[i]));
        }
        if all {
            lemma_all_comes(w, ps, at, mays);
        } else {
            lemma_any_comes(w, ps, at, mays);
        }
        let had = if all {
            all_of(mays)
        } else {
            any_of(mays)
        };
        assert forall|f: Fate<Said>| #[trigger] had(f) implies out(joined(may, all))(f) by {
            let fates = if all {
                choose|fates: Seq<Fate<Said>>| #[trigger]
                    drawn(mays, fates) && f == joined_all(fates)
            } else {
                choose|fates: Seq<Fate<Said>>| #[trigger]
                    drawn(mays, fates) && f == joined_any(fates)
            };
            lemma_said(may, mays, fates, all, f);
        }
        lemma_wider(w, p, at, had, out(joined(may, all)));
    }
}

/// The same of the outcomes.
proof fn lemma_said(
    may: Seq<spec_fn(bool) -> bool>,
    mays: Seq<May>,
    fates: Seq<Fate<Said>>,
    all: bool,
    f: Fate<Said>,
)
    requires
        mays == may.map_values(|m: spec_fn(bool) -> bool| out(m)),
        drawn(mays, fates),
        f == if all {
            joined_all(fates)
        } else {
            joined_any(fates)
        },
    ensures
        out(joined(may, all))(f),
{
    let one = |i: int| fates[i];
    assert forall|i: int| 0 <= i < fates.len() implies (#[trigger] one(i)) is Ok && may[i](
        one(i)->Ok_0 is True,
    ) by {
        assert(mays[i](fates[i]));
    }
    lemma_each(fates.len(), one);
    let said = in_order(fates)->Ok_0;
    assert forall|i: int| 0 <= i < said.len() implies may[i]((#[trigger] said[i]) is True) by {
        assert(one(i) == Ok::<Said, Stop>(said[i]));
    }
    let b = f->Ok_0 is True;
    if b == all {
        assert forall|i: int| 0 <= i < may.len() implies (#[trigger] may[i])(b) by {
            assert(said.contains(said[i]));
        }
    } else if all {
        let i = choose|i: int| 0 <= i < said.len() && !((#[trigger] said[i]) is True);
        assert(exists|i: int| 0 <= i < said.len() && !((#[trigger] said[i]) is True)) by {
            if forall|i: int| 0 <= i < said.len() ==> (#[trigger] said[i]) is True {
                assert forall|t: Said| said.contains(t) implies t is True by {}
            }
        }
        assert(may[i](b));
    } else {
        assert(said.contains(Said::True));
        let i = choose|i: int| 0 <= i < said.len() && said[i] == Said::True;
        assert(may[i](b));
    }
}

/// The parts of a chain, joined, come to what the chain may.
proof fn lemma_chain(
    r: Predicate,
    of: Seq<Predicate>,
    parts: Seq<Written<'_>>,
    all: bool,
    d: Definitions,
    depth: nat,
    on: meaning::Page,
    within: Seq<Word>,
)
    requires
        of.len() == parts.len(),
        forall|i: int|
            0 <= i < of.len() ==> comes_so(
                #[trigger] of[i],
                d,
                depth + 1,
                of_tree(on, *parts[i].of, parts[i].nots@.len(), within),
            ),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> if all {
                p matches means::Predicate::All(ps) && each_says(of, ps)
            } else {
                p matches means::Predicate::Any(ps) && each_says(of, ps)
            },
    ensures
        comes_so(r, d, depth, of_join(on, parts, all, within)),
{
    let whole = of_join(on, parts, all, within);
    assert forall|q: Asked, w: World, at: Scope, room: Room|
        #![trigger speaks_of(q, w, at), fits(room, depth)]
        speaks_of(q, w, at) && q.rule == d && fits(room, depth) implies comes(
        w,
        r,
        at,
        |b: bool| whole(q, room, b),
    ) by {
        assert(fits(room, depth + 1));
        let mays = Seq::new(
            of.len(),
            |i: int| |b: bool| may_part(q, on, parts[i], b, within, room),
        );
        assert forall|i: int| 0 <= i < of.len() implies comes(w, #[trigger] of[i], at, mays[i]) by {
            let one = of_tree(on, *parts[i].of, parts[i].nots@.len(), within);
            assert(comes_so(of[i], d, depth + 1, one));
            lemma_comes_wider(w, of[i], at, |b: bool| one(q, room, b), mays[i]);
        }
        lemma_joined(r, of, all, w, at, mays);
        assert forall|b: bool| #[trigger] joined(mays, all)(b) implies whole(q, room, b) by {
            if b == all {
                assert forall|i: int| 0 <= i < parts.len() implies may_part(
                    q,
                    on,
                    #[trigger] parts[i],
                    b,
                    within,
                    room,
                ) by {
                    assert(mays[i](b));
                }
            } else {
                let i = choose|i: int| 0 <= i < mays.len() && (#[trigger] mays[i])(b);
                assert(may_part(q, on, parts[i], b, within, room));
            }
        }
        lemma_comes_wider(w, r, at, joined(mays, all), |b: bool| whole(q, room, b));
    }
}

/// The condition of a macro comes to what its name may.
proof fn lemma_expanded(
    r: Predicate,
    d: Definitions,
    depth: nat,
    part: Written<'_>,
    e: Expr,
    on: meaning::Page,
    name: Word,
    within: Seq<Word>,
)
    requires
        depth < MAX_NEST,
        part.is(e),
        on.shift == 0,
        macro_text(d, name) == Some(on.text),
        condition_in(d, on.text) == Some((e, 0nat)),
        comes_so(r, d, depth + 1, of_tree(on, *part.of, part.nots@.len(), within.push(name))),
    ensures
        comes_so(r, d, depth, of_name(name, within)),
{
    let (inner, whole) = (
        of_tree(on, *part.of, part.nots@.len(), within.push(name)),
        of_name(name, within),
    );
    assert forall|q: Asked, w: World, at: Scope, room: Room|
        #![trigger speaks_of(q, w, at), fits(room, depth)]
        speaks_of(q, w, at) && q.rule == d && fits(room, depth) implies comes(
        w,
        r,
        at,
        |b: bool| whole(q, room, b),
    ) by {
        let less = Room { macros: (room.macros - 1) as nat };
        assert(fits(less, depth + 1));
        assert forall|b: bool| #[trigger] inner(q, less, b) implies whole(q, room, b) by {
            lemma_may_part(q, on, part, e, b, within.push(name), less);
        }
        lemma_comes_wider(w, r, at, |b: bool| inner(q, less, b), |b: bool| whole(q, room, b));
    }
}

/// The predicates of some exceptions, each that it does not hold, come to that
/// none does. `which` says whose they are; the others say nothing.
proof fn lemma_no_exception(r: Predicate, of: Seq<Predicate>, which: Seq<int>, d: Definitions)
    requires
        are_exceptions(of, which, d, d.exceptions@.len()),
        of.len() == 1 && r == of[0] || forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(of, ps)),
    ensures
        comes_so(r, d, 0, of_no_exception(d.exceptions@.len())),
{
    let n = d.exceptions@.len();
    let whole = of_no_exception(n);
    assert forall|q: Asked, w: World, at: Scope, room: Room|
        #![trigger speaks_of(q, w, at), fits(room, 0)]
        speaks_of(q, w, at) && q.rule == d && fits(room, 0) implies comes(
        w,
        r,
        at,
        |b: bool| whole(q, room, b),
    ) by {
        let mays = Seq::new(
            of.len(),
            |k: int| |b: bool| may_except(q, d.exceptions@[which[k]], !b, room),
        );
        assert forall|k: int| 0 <= k < of.len() implies comes(w, #[trigger] of[k], at, mays[k]) by {
            let one = of_exception(d.exceptions@[which[k]], true);
            assert(comes_so(of[k], d, 0, one));
            lemma_comes_wider(w, of[k], at, |b: bool| one(q, room, b), mays[k]);
        }
        assert forall|b: bool| #[trigger] joined(mays, true)(b) implies whole(q, room, b) by {
            if b {
                assert forall|i: int| 0 <= i < n implies may_except(
                    q,
                    #[trigger] q.rule.exceptions@[i],
                    false,
                    room,
                ) by {
                    if which.contains(i) {
                        let k = choose|k: int| 0 <= k < which.len() && which[k] == i;
                        assert(mays[k](true));
                    }
                }
            } else {
                let k = choose|k: int| 0 <= k < mays.len() && (#[trigger] mays[k])(b);
                assert(may_except(q, q.rule.exceptions@[which[k]], true, room));
            }
        }
        if of.len() == 1 && r == of[0] {
            assert(comes(w, of[0], at, mays[0]));
            assert forall|b: bool| #[trigger] mays[0](b) implies joined(mays, true)(b) by {}
            lemma_comes_wider(w, r, at, mays[0], joined(mays, true));
        } else {
            lemma_joined(r, of, true, w, at, mays);
        }
        lemma_comes_wider(w, r, at, joined(mays, true), |b: bool| whole(q, room, b));
    }
}

/// Whether these are the first so many exceptions of a rule, each that it does
/// not hold, but for those that say nothing.
spec fn are_exceptions(of: Seq<Predicate>, which: Seq<int>, d: Definitions, n: nat) -> bool {
    &&& of.len() == which.len()
    &&& forall|k: int|
        0 <= k < which.len() ==> 0 <= #[trigger] which[k] < n && comes_so(
            of[k],
            d,
            0,
            of_exception(d.exceptions@[which[k]], true),
        )
    &&& forall|i: int|
        0 <= i < n && !which.contains(i) ==> exception_text(#[trigger] d.exceptions@[i]) is Nothing
}

/// How deep the macros of a rule may nest.
spec fn enough() -> Room {
    Room { macros: MAX_NEST as nat }
}

/// Whether a rule may alert on an event of a run, or may not.
spec fn alerts(w: World, d: Definitions, text: Word) -> Either {
    |row: Record|
        |b: bool|
            may_alert(
                Asked { env: w.env, own: w.module.tokenizers, rule: d, row },
                text,
                b,
                enough(),
            )
}

/// What the filters of a plan read, and where it stands.
spec fn source_in(p: means::Plan, at: Scope) -> (means::Plan, Scope)
    decreases p,
{
    match p {
        means::Plan::Filter { input, .. } => source_in(*input, at.part(0)),
        _ => (p, at),
    }
}

/// Whether a plan is every event of a source.
spec fn reads_all(p: means::Plan, source: Word) -> bool {
    p matches means::Plan::Source { names, clock, window } && names == seq![source] && clock
        == means::Choice::Set(Clock::Time) && window is Run
}

/// Whether a plan gives, in every run, the events of a rule's source that the
/// rule may alert on, in their order, without those that it may not. It stops
/// only where the reading of the source does.
spec fn gives(p: means::Plan, d: Definitions, text: Word) -> bool {
    forall|w: World, at: Scope| #[trigger] gives_in(w, p, at, d, text)
}

/// The same in one run.
spec fn gives_in(w: World, p: means::Plan, at: Scope, d: Definitions, text: Word) -> bool {
    let (source, here) = source_in(p, at);
    reads_all(source, source_of(d)) && sifts(
        table(w, p, at),
        table(w, source, here),
        alerts(w, d, text),
    )
}

/// The filter of the box that a whole rule is gives what it alerts on.
proof fn lemma_gives_box(
    main: means::Plan,
    condition: Predicate,
    name: Word,
    d: Definitions,
    text: Word,
)
    requires
        comes_so(condition, d, 0, of_host(name)),
        is_first(main, condition, d),
        ({
            ||| name == "lists"@ && !plain_lists(d)
            ||| name == "exceptions"@ && plain_lists(d) && !all_stay_apart(d)
        }),
    ensures
        gives(main, d, text),
{
    assert forall|w: World, at: Scope| #[trigger] gives_in(w, main, at, d, text) by {
        let source = *main->Filter_input;
        reveal_with_fuel(source_in, 4);
        let meets = of_row(w, d, of_host(name));
        lemma_heard(w, condition, main->Filter_condition, d, of_host(name));
        lemma_one_filter(w, main, at, meets);
        let of = table(w, source, at.part(0));
        let whole = alerts(w, d, text);
        assert forall|row: Record, b: bool| #[trigger] meets(row)(b) implies whole(row)(b) by {}
        lemma_sifts_wider(table(w, main, at), of, meets, whole);
    }
}

/// The filter of a condition, and one of its exceptions on top where there are
/// any, give what the rule alerts on.
proof fn lemma_gives(
    main: means::Plan,
    condition: Predicate,
    but: Option<Predicate>,
    d: Definitions,
    text: Word,
)
    requires
        plain_lists(d),
        all_stay_apart(d),
        comes_so(condition, d, 0, of_condition(text)),
        match but {
            Some(but) => {
                &&& comes_so(but, d, 0, of_no_exception(d.exceptions@.len()))
                &&& main matches means::Plan::Filter { input, condition: not } && says(
                    but.formal(),
                    not,
                ) && is_first(*input, condition, d)
            },
            None => {
                &&& is_first(main, condition, d)
                &&& forall|i: int|
                    0 <= i < d.exceptions@.len() ==> exception_text(
                        #[trigger] d.exceptions@[i],
                    ) is Nothing
            },
        },
    ensures
        gives(main, d, text),
{
    let n = d.exceptions@.len();
    assert forall|w: World, at: Scope| #[trigger] gives_in(w, main, at, d, text) by {
        let (first, here) = if but is Some {
            (*main->Filter_input, at.part(0))
        } else {
            (main, at)
        };
        let source = *first->Filter_input;
        reveal_with_fuel(source_in, 4);
        let meets = of_row(w, d, of_condition(text));
        lemma_heard(w, condition, first->Filter_condition, d, of_condition(text));
        lemma_one_filter(w, first, here, meets);
        let of = table(w, source, here.part(0));
        let whole = alerts(w, d, text);
        if but is Some {
            let passes = of_row(w, d, of_no_exception(n));
            lemma_heard(w, but->0, main->Filter_condition, d, of_no_exception(n));
            lemma_one_filter(w, main, at, passes);
            lemma_sifts_twice(table(w, main, at), table(w, first, here), of, meets, passes);
            lemma_sifts_wider(table(w, main, at), of, both(meets, passes), whole);
        } else {
            assert forall|row: Record, b: bool| #[trigger] meets(row)(b) implies whole(row)(b) by {}
            lemma_sifts_wider(table(w, main, at), of, meets, whole);
        }
    }
}

/// Whether a plan is the filter of a condition over a rule's source.
spec fn is_first(p: means::Plan, condition: Predicate, d: Definitions) -> bool {
    p matches means::Plan::Filter { input, condition: it } && says(condition.formal(), it)
        && reads_all(*input, source_of(d))
}

/// What a part of a rule may come to for a row of a run.
spec fn of_row(w: World, d: Definitions, may: Part) -> Either {
    |row: Record|
        |b: bool| may(Asked { env: w.env, own: w.module.tokenizers, rule: d, row }, enough(), b)
}

/// A predicate comes to that wherever it stands.
proof fn lemma_heard(w: World, of: Predicate, p: means::Predicate, d: Definitions, may: Part)
    requires
        comes_so(of, d, 0, may),
        says(of.formal(), p),
    ensures
        forall|here: Scope| #[trigger] comes_to(w, p, here, out(of_row(w, d, may)(here.row))),
{
    assert forall|here: Scope| #[trigger]
        comes_to(w, p, here, out(of_row(w, d, may)(here.row))) by {
        let q = Asked { env: w.env, own: w.module.tokenizers, rule: d, row: here.row };
        assert(speaks_of(q, w, here));
        assert(fits(enough(), 0));
        assert(comes(w, of, here, |b: bool| may(q, enough(), b)));
        lemma_wider(
            w,
            p,
            here,
            out(|b: bool| may(q, enough(), b)),
            out(of_row(w, d, may)(here.row)),
        );
    }
}

#[expect(
    clippy::elidable_lifetime_names,
    reason = "Verus wants the generics of a type invariant's impl to be named"
)]
impl<'q> Work<'q> {
    #[verifier::type_invariant]
    spec fn loaded(self) -> bool {
        lists_of(self.lists) == *self.definitions
    }
}

impl Work<'_> {
    /// Whether it is where another was, with more made.
    spec fn follows(self, before: Self) -> bool {
        &&& self.session.keeps(before.session)
        &&& self.definitions == before.definitions
        &&& views(self.expanding@) == views(before.expanding@)
        &&& before.cut ==> self.cut
    }
}

} // verus!

#[verus_verify]
impl<'q> Work<'q> {
    #[verus_spec(r =>
        requires
            lists_of(lists) == *definitions,
        ensures
            r.session == session,
            *r.definitions == *definitions,
            views(r.expanding@) == Seq::<Word>::empty(),
            !r.cut,
            r.expansions == 0,
    )]
    fn new(session: Session<'q>, definitions: &'q Definitions, lists: Listed) -> Self {
        let r = Self {
            session,
            definitions,
            lists,
            expanding: Vec::new(),
            expansions: 0,
            cut: false,
        };
        proof! { assert(views(r.expanding@) =~= Seq::<Word>::empty()); }
        r
    }

    /// Says to the session which lists were read.
    #[verus_spec(
        ensures
            final(self).follows(*old(self)),
            final(self).cut == old(self).cut,
            final(self).expansions == old(self).expansions,
    )]
    fn read_lists(&mut self, names: Vec<String>) {
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                self.follows(*old(self)),
                self.cut == old(self).cut,
                self.expansions == old(self).expansions,
        ))]
        for name in names {
            self.session.used(as_used("list", &name));
        }
    }

    /// Says to the session which connectives the query writes.
    #[verus_spec(
        ensures
            final(self).follows(*old(self)),
            final(self).cut == old(self).cut,
            final(self).expansions == old(self).expansions,
    )]
    fn outline(&mut self, part: &Written<'_>, text: Text<'_>) {
        let shapes = part::shapes(part, text);
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                self.follows(*old(self)),
                self.cut == old(self).cut,
                self.expansions == old(self).expansions,
        ))]
        for (at, what, of) in shapes {
            self.session.connective(at, what, &of);
        }
    }

    /// A part of a condition as a predicate, with its place.
    #[verus_spec(r =>
        requires
            depth <= MAX_NEST,
            views(old(self).expanding@).len() <= depth,
            !(*part.of is Not),
        ensures
            final(self).follows(*old(self)),
            final(self).cut ==> old(self).cut || past(*old(self).definitions, text.text@, *part.of, (depth + 2 * part.nots@.len()) as nat, old(self).expansions as nat, views(old(self).expanding@)),
            !final(self).cut ==> final(self).expansions <= old(self).expansions + expansions(*old(self).definitions, *part.of, views(old(self).expanding@)),
            !final(self).cut ==> comes_so(r, *old(self).definitions, depth as nat, of_tree(page(text), *part.of, part.nots@.len(), views(old(self).expanding@))),
        decreases MAX_NEST + 4 - depth, 2nat,
    )]
    #[expect(
        clippy::manual_div_ceil,
        reason = "the prover has no meaning for `div_ceil`"
    )]
    fn predicate(&mut self, part: &Written<'_>, text: Text<'_>, depth: usize) -> Predicate {
        proof_decl! {
            let ghost (d, within) = (*self.definitions, views(self.expanding@));
            let ghost (on, e, n) = (page(text), *part.of, part.nots@.len());
        }
        // A `not` is two levels of the module: it and its `settle`.
        let fit = (MAX_NEST - depth + 1) / 2;
        let (mut made, mut i) = if part.nots.len() > fit {
            (self.too_deep(part.nots[fit], text), fit)
        } else {
            let inner = depth + 2 * part.nots.len();
            let made = self.positive(part, text, inner);
            proof! {
                if !self.cut {
                    lemma_more(made, d, inner as nat, of_tree(on, e, 0, within), depth as nat, of_tree(on, e, 0, within));
                }
            }
            (made, part.nots.len())
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.follows(*old(self)),
                d == *old(self).definitions,
                i <= n,
                n == part.nots@.len(),
                self.cut ==> old(self).cut || past(d, text.text@, e, (depth + 2 * n) as nat, old(self).expansions as nat, within),
                !self.cut ==> self.expansions <= old(self).expansions + expansions(d, e, within),
                !self.cut ==> comes_so(made, d, depth as nat, of_tree(on, e, (n - i) as nat, within)),
            decreases i
        ))]
        while i > 0 {
            i -= 1;
            let below = if i + 1 < part.nots.len() {
                part.nots[i + 1]
            } else {
                part.at
            };
            proof_decl! { let ghost was = made; }
            let settled = self.here(below).put(Predicate::settle(made));
            made = self.here(part.nots[i]).put(Predicate::not(settled));
            proof! {
                if !self.cut {
                    let (had, has) = (of_tree(on, e, (n - i - 1) as nat, within), of_tree(on, e, (n - i) as nat, within));
                    assert forall|q: Asked, w: World, at: Scope, room: Room|
                        #![trigger speaks_of(q, w, at), fits(room, depth as nat)]
                        speaks_of(q, w, at) && q.rule == d && fits(room, depth as nat) implies
                        comes(w, made, at, |b: bool| has(q, room, b)) by {
                        assert(comes(w, was, at, |b: bool| had(q, room, b)));
                        lemma_negated(made, settled, was, w, at, |b: bool| had(q, room, b), |b: bool| has(q, room, b));
                    }
                }
            }
        }
        made
    }

    /// A part that is past a limit.
    #[verus_spec(r =>
        ensures
            final(self).follows(*old(self)),
            final(self).cut,
    )]
    fn too_deep(&mut self, at: ByteSpan, text: Text<'_>) -> Predicate {
        proof! { use_type_invariant(&*self); }
        self.cut = true;
        let args = vec![Argument::Of(Term::text(text.at(at)))];
        let of = Cannot::new("condition", Why::Unsupported, Kind::TooDeep);
        host::host(&of, args, self.here(at))
    }

    /// Where a part is, with the macros around it.
    #[verus_spec]
    fn here(&self, at: ByteSpan) -> Place<'_> {
        Place {
            at: self.session.place(at),
            via: self.session.via(),
        }
    }

    /// A box over the whole event, which anything may decide.
    #[verus_spec(r =>
        ensures
            forall|d: Definitions, depth: nat| #[trigger] comes_so(r, d, depth, of_host(name@)),
            forall|d: Definitions, depth: nat| #[trigger] comes_so(r, d, depth, of_any()),
    )]
    fn of_row(&self, name: &str, why: Why, at: ByteSpan) -> Predicate {
        let of = Cannot::new(name, why, Kind::ByAnything);
        let args = vec![Argument::Row];
        proof_decl! { let ghost given = args@; }
        let r = host::host(&of, args, self.here(at));
        proof! {
            assert(given =~= seq![Argument::Row]);
            assert(beyond(of) == by_anything(name@));
            assert forall|q: Asked, w: World, here: Scope| #[trigger] speaks_of(q, w, here) implies
                comes(w, r, here, |b: bool| host_says(q, by_anything(name@), seq![event(q)], b)) by {
                assert(all_argued(w, given, here, seq![event(q)]));
            }
            assert forall|d: Definitions, depth: nat| #[trigger] comes_so(r, d, depth, of_host(name@)) by {
                assert forall|q: Asked, w: World, here: Scope, room: Room|
                    #![trigger speaks_of(q, w, here), fits(room, depth)]
                    speaks_of(q, w, here) && q.rule == d && fits(room, depth) implies
                    comes(w, r, here, |b: bool| of_host(name@)(q, room, b)) by {
                    lemma_comes_wider(w, r, here, |b: bool| host_says(q, by_anything(name@), seq![event(q)], b), |b: bool| of_host(name@)(q, room, b));
                }
            }
            assert forall|d: Definitions, depth: nat| #[trigger] comes_so(r, d, depth, of_any()) by {
                assert(comes_so(r, d, depth, of_host(name@)));
                lemma_more(r, d, depth, of_host(name@), depth, of_any());
            }
        }
        r
    }

    /// The same without its `not`s.
    #[verus_spec(r =>
        requires
            depth <= MAX_NEST + 1,
            views(old(self).expanding@).len() <= depth,
            !(*part.of is Not),
        ensures
            final(self).follows(*old(self)),
            final(self).cut ==> old(self).cut || past(*old(self).definitions, text.text@, *part.of, depth as nat, old(self).expansions as nat, views(old(self).expanding@)),
            !final(self).cut ==> final(self).expansions <= old(self).expansions + expansions(*old(self).definitions, *part.of, views(old(self).expanding@)),
            !final(self).cut ==> comes_so(r, *old(self).definitions, depth as nat, of_tree(page(text), *part.of, 0, views(old(self).expanding@))),
        decreases MAX_NEST + 4 - depth, 1nat,
    )]
    fn positive(&mut self, part: &Written<'_>, text: Text<'_>, depth: usize) -> Predicate {
        let at = part.at;
        if depth >= MAX_NEST {
            return self.too_deep(at, text);
        }
        proof_decl! {
            let ghost (d, within) = (*self.definitions, views(self.expanding@));
            let ghost (on, e) = (page(text), *part.of);
            let ghost whole = of_tree(on, e, 0, within);
        }
        match part.of {
            Expr::And(..) | Expr::Or(..) => {
                let all = matches!(part.of, Expr::And(..));
                let parts = part::chain(part.of, text);
                let made = self.each(&parts, text, depth + 1);
                proof_decl! { let ghost of = made@; }
                proof! {
                    assert(measured(d, within, e, parts@, writes_not_twice(text.text@)));
                    if self.cut && !old(self).cut {
                        lemma_past_joined(d, text.text@, e, parts@, depth as nat, old(self).expansions as nat, within);
                    }
                }
                let joined = if all {
                    Predicate::all(made)
                } else {
                    Predicate::some_of(made)
                };
                let r = self.here(at).put(joined);
                proof! {
                    if !self.cut {
                        lemma_chain(r, of, parts@, all, d, depth as nat, on, within);
                        lemma_more(r, d, depth as nat, of_join(on, parts@, all, within), depth as nat, whole);
                    }
                }
                r
            }
            Expr::Identifier(name, _) => {
                let r = self.name(name, at, depth);
                proof! {
                    if !self.cut {
                        lemma_more(r, d, depth as nat, of_name(name@, within), depth as nat, whole);
                    }
                }
                r
            }
            Expr::Unary { left, span, .. } => {
                let made = compare::unary(self.definitions, left, text, *span, self.here(at));
                proof! { use_type_invariant(&*self); }
                self.cut = self.cut || made.cut;
                proof! {
                    if !self.cut {
                        assert forall|q: Asked, w: World, here: Scope, room: Room|
                            #![trigger speaks_of(q, w, here), fits(room, depth as nat)]
                            speaks_of(q, w, here) && q.rule == d && fits(room, depth as nat) implies
                            comes(w, made.of, here, |b: bool| whole(q, room, b)) by {
                            let says = existence(q, on, **left, *span);
                            assert(told(w, made.of, here, q, says));
                            lemma_comes_wider(w, made.of, here, |b: bool| may_say(q, says, b), |b: bool| whole(q, room, b));
                        }
                    }
                }
                made.of
            }
            Expr::Binary {
                left,
                op,
                right,
                span,
                ..
            } => {
                let sides = (&**left, op.as_str(), &**right);
                let place = self.here(at);
                let made = compare::binary(self.definitions, sides, text, *span, place);
                proof! { use_type_invariant(&*self); }
                self.cut = self.cut || made.cut;
                proof! {
                    if !self.cut {
                        assert forall|q: Asked, w: World, here: Scope, room: Room|
                            #![trigger speaks_of(q, w, here), fits(room, depth as nat)]
                            speaks_of(q, w, here) && q.rule == d && fits(room, depth as nat) implies
                            comes(w, made.of, here, |b: bool| whole(q, room, b)) by {
                            let says = comparison(q, on, **left, op@, **right, *span);
                            assert(told(w, made.of, here, q, says));
                            lemma_comes_wider(w, made.of, here, |b: bool| may_say(q, says, b), |b: bool| whole(q, room, b));
                        }
                    }
                }
                made.of
            }
            // The parser makes a condition of nothing else.
            _ => self.too_deep(at, text),
        }
    }

    /// Each of some parts.
    #[verus_spec(r =>
        requires
            depth <= MAX_NEST,
            views(old(self).expanding@).len() <= depth,
            forall|i: int| 0 <= i < parts@.len() ==> !(*(#[trigger] parts@[i]).of is Not),
        ensures
            final(self).follows(*old(self)),
            r@.len() == parts@.len(),
            final(self).cut ==> old(self).cut || past_parts(*old(self).definitions, text.text@, parts@, depth as nat, old(self).expansions as nat, views(old(self).expanding@)),
            !final(self).cut ==> final(self).expansions <= old(self).expansions + total(*old(self).definitions, parts@, views(old(self).expanding@)),
            !final(self).cut ==> forall|i: int| 0 <= i < r@.len() ==>
                comes_so(#[trigger] r@[i], *old(self).definitions, depth as nat, of_tree(page(text), *parts@[i].of, parts@[i].nots@.len(), views(old(self).expanding@))),
        decreases MAX_NEST + 4 - depth, 3nat,
    )]
    fn each(&mut self, parts: &[Written<'_>], text: Text<'_>, depth: usize) -> Vec<Predicate> {
        let mut made: Vec<Predicate> = Vec::with_capacity(parts.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                made@.len() == i,
                depth <= MAX_NEST,
                views(old(self).expanding@).len() <= depth,
                forall|k: int| 0 <= k < parts@.len() ==> !(*(#[trigger] parts@[k]).of is Not),
                self.follows(*old(self)),
                self.cut ==> old(self).cut || past_parts(*old(self).definitions, text.text@, parts@, depth as nat, old(self).expansions as nat, views(old(self).expanding@)),
                !self.cut ==> self.expansions <= old(self).expansions + total(*old(self).definitions, parts@.take(i as int), views(old(self).expanding@)),
                !self.cut ==> forall|k: int| 0 <= k < i ==>
                    comes_so(#[trigger] made@[k], *old(self).definitions, depth as nat, of_tree(page(text), *parts@[k].of, parts@[k].nots@.len(), views(old(self).expanding@))),
            decreases parts@.len() - i
        ))]
        while i < parts.len() {
            proof_decl! { let ghost (cut, before) = (self.cut, self.expansions); }
            let one = self.predicate(&parts[i], text, depth);
            proof! {
                let (d, within) = (*old(self).definitions, views(old(self).expanding@));
                lemma_some_total(d, parts@, i + 1, within);
                assert(parts@.take(i + 1).drop_last() =~= parts@.take(i as int));
                assert(parts@.take(i + 1).last() == parts@[i as int]);
                if self.cut && !cut && before + expansions(d, *parts@[i as int].of, within) <= MAX_EXPANSIONS {
                    assert(past(d, text.text@, *parts@[i as int].of, (depth + 2 * parts@[i as int].nots@.len()) as nat, 0, within));
                }
            }
            made.push(one);
            i += 1;
        }
        proof! { assert(parts@.take(parts@.len() as int) =~= parts@); }
        made
    }

    /// A macro, expanded in place.
    #[verus_spec(r =>
        requires
            depth < MAX_NEST,
            views(old(self).expanding@).len() <= depth,
        ensures
            final(self).follows(*old(self)),
            final(self).cut ==> old(self).cut
                || depth + name_height(*old(self).definitions, name@, views(old(self).expanding@)) >= MAX_NEST
                || old(self).expansions + name_expands(*old(self).definitions, name@, views(old(self).expanding@)) > MAX_EXPANSIONS
                || !name_lowerable(*old(self).definitions, name@, views(old(self).expanding@)),
            !final(self).cut ==> final(self).expansions <= old(self).expansions + name_expands(*old(self).definitions, name@, views(old(self).expanding@)),
            !final(self).cut ==> comes_so(r, *old(self).definitions, depth as nat, of_name(name@, views(old(self).expanding@))),
        decreases MAX_NEST + 4 - depth, 0nat,
    )]
    fn name(&mut self, name: &str, at: ByteSpan, depth: usize) -> Predicate {
        proof_decl! {
            let ghost (d, within) = (*self.definitions, views(self.expanding@));
            let ghost whole = of_name(name@, within);
        }
        let Some((condition, from)) = macro_of(self.definitions, name) else {
            let r = self.of_row(name, Why::Unresolved, at);
            proof! {
                assert(comes_so(r, d, depth as nat, of_host(name@)));
                lemma_more(r, d, depth as nat, of_host(name@), depth as nat, whole);
            }
            return r;
        };
        // Falco refuses a macro that calls itself.
        if is_among(&self.expanding, name) {
            let r = self.of_row(name, Why::Closed, at);
            proof! {
                assert(comes_so(r, d, depth as nat, of_any()));
                lemma_more(r, d, depth as nat, of_any(), depth as nat, whole);
            }
            return r;
        }
        if self.expansions >= MAX_EXPANSIONS {
            proof! { use_type_invariant(&*self); }
            self.cut = true;
            return self.of_row(name, Why::Unsupported, at);
        }
        proof! { use_type_invariant(&*self); }
        let Some((ast, read)) = alone(&self.lists, condition) else {
            let r = self.of_row(name, Why::Closed, at);
            proof! {
                assert(comes_so(r, d, depth as nat, of_any()));
                lemma_more(r, d, depth as nat, of_any(), depth as nat, whole);
            }
            return r;
        };
        proof! { use_type_invariant(&*self); }
        self.expansions += 1;
        self.session.used(as_used("macro", name));
        self.session.enter(name, at, from);
        self.expanding.push(name.to_owned());
        proof! { assert(views(self.expanding@) =~= within.push(name@)); }
        let text = Text::new(condition, 0);
        let part = Written::of(&ast, text, 0);
        let made = self.predicate(&part, text, depth + 1);
        self.read_lists(read);
        proof! {
            lemma_bare(d, ast, within.push(name@));
        }
        proof! {
            if !self.cut {
                lemma_expanded(made, d, depth as nat, part, ast, page(text), name@, within);
            }
        }
        proof_decl! { let ghost inside = self.expanding@; }
        self.expanding.pop();
        proof! {
            assert(self.expanding@ == inside.drop_last());
            assert(views(self.expanding@) =~= views(inside).drop_last());
            assert(within.push(name@).drop_last() =~= within);
        }
        self.session.leave();
        made
    }

    /// That no exception of the rule holds, each as Falco writes it into the
    /// condition; `None` where all of them say nothing.
    #[verus_spec(r =>
        requires
            views(old(self).expanding@).len() == 0,
        ensures
            final(self).follows(*old(self)),
            final(self).cut ==> old(self).cut || !exceptions_within(*old(self).definitions, old(self).definitions.exceptions@, old(self).expansions as nat),
            !final(self).cut ==> final(self).expansions <= old(self).expansions + all_expand(*old(self).definitions, old(self).definitions.exceptions@),
            !final(self).cut ==> match r {
                Some(of) => comes_so(of, *old(self).definitions, 0, of_no_exception(old(self).definitions.exceptions@.len())),
                None => forall|i: int| 0 <= i < old(self).definitions.exceptions@.len() ==>
                    exception_text(#[trigger] old(self).definitions.exceptions@[i]) is Nothing,
            },
    )]
    fn no_exception(&mut self, all: ByteSpan) -> Option<Predicate> {
        let definitions: &'q Definitions = self.definitions;
        let mut made: Vec<Predicate> = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost d = *self.definitions; let ghost mut which: Seq<int> = Seq::empty(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= definitions.exceptions@.len(),
                *definitions == d,
                d == *old(self).definitions,
                views(old(self).expanding@).len() == 0,
                self.follows(*old(self)),
                self.cut ==> old(self).cut || !exceptions_within(d, d.exceptions@, old(self).expansions as nat),
                !self.cut ==> self.expansions <= old(self).expansions + all_expand(d, d.exceptions@.take(i as int)),
                !self.cut ==> are_exceptions(made@, which, d, i as nat),
            decreases definitions.exceptions@.len() - i
        ))]
        while i < definitions.exceptions.len() {
            let exception = &definitions.exceptions[i];
            proof_decl! { let ghost (had, before) = (which, made@); }
            self.session.enter(&exception.name, all, "rule");
            if let Some(inner) = self.exception(exception, all) {
                let settled = Predicate::settle(inner);
                let placed = self.here(all).put(settled);
                let not = self.here(all).put(Predicate::not(placed));
                made.push(not);
                proof! {
                    which = which.push(i as int);
                    if !self.cut {
                        lemma_not_excepted(not, placed, inner, d, *exception);
                    }
                }
            }
            proof! {
                if !self.cut {
                    lemma_one_exception_more(before, had, made@, which, d, i as nat);
                }
                lemma_some_expand(d, d.exceptions@, i + 1);
                assert(d.exceptions@.take(i + 1).drop_last() =~= d.exceptions@.take(i as int));
                assert(d.exceptions@.take(i + 1).last() == d.exceptions@[i as int]);
            }
            self.session.leave();
            i += 1;
        }
        proof! { assert(d.exceptions@.take(d.exceptions@.len() as int) =~= d.exceptions@); }
        proof_decl! { let ghost of = made@; }
        if made.is_empty() {
            return None;
        }
        let r = if made.len() == 1 {
            made.remove(0)
        } else {
            self.here(all).put(Predicate::all(made))
        };
        proof! {
            if !self.cut {
                lemma_no_exception(r, of, which, d);
            }
        }
        Some(r)
    }

    /// Whether an exception holds for an event; `None` for one that says nothing.
    #[verus_spec(r =>
        requires
            views(old(self).expanding@).len() == 0,
        ensures
            final(self).follows(*old(self)),
            final(self).cut ==> old(self).cut || exception_past(*old(self).definitions, *exception, old(self).expansions as nat),
            !final(self).cut ==> final(self).expansions <= old(self).expansions + exception_expands(*old(self).definitions, *exception),
            match r {
                Some(of) => !final(self).cut ==> comes_so(of, *old(self).definitions, 0, of_exception(*exception, false)),
                None => exception_text(*exception) is Nothing,
            },
    )]
    fn exception(&mut self, exception: &Exception, all: ByteSpan) -> Option<Predicate> {
        proof_decl! { let ghost d = *self.definitions; let ghost whole = of_exception(*exception, false); }
        let text = match written(exception) {
            Ok(None) => return None,
            Ok(Some(text)) => text,
            Err(why) => {
                let r = self.of_row("exceptions", why, all);
                proof! {
                    if exception_text(*exception) is NotGiven {
                        assert(comes_so(r, d, 0, of_host("exceptions"@)));
                        lemma_more(r, d, 0, of_host("exceptions"@), 0, whole);
                    } else {
                        assert(comes_so(r, d, 0, of_any()));
                        lemma_more(r, d, 0, of_any(), 0, whole);
                    }
                }
                return Some(r);
            }
        };
        proof! { use_type_invariant(&*self); }
        let Some((ast, read)) = alone(&self.lists, &text) else {
            // Falco refuses the rule.
            let r = self.closed(&text, all);
            proof! {
                assert(comes_so(r, d, 0, of_any()));
                lemma_more(r, d, 0, of_any(), 0, whole);
            }
            return Some(r);
        };
        let on = Text::new(&text, 0);
        let part = Written::of(&ast, on, 0);
        proof_decl! { let ghost within = views(self.expanding@); }
        // Around it stand a filter, a `not` and its `settle`.
        let r = self.predicate(&part, on, 3);
        proof! {
            lemma_bare(d, ast, within);
            assert(within =~= Seq::<Word>::empty());
            if !self.cut {
                let had = of_tree(page(on), *part.of, part.nots@.len(), within);
                assert forall|q: Asked, room: Room, b: bool| q.rule == d && fits(room, 0) && #[trigger] had(q, room, b)
                    implies whole(q, room, b) by {
                    lemma_may_part(q, page(on), part, ast, b, within, room);
                }
                lemma_more(r, d, 3, had, 0, whole);
            }
        }
        self.read_lists(read);
        Some(r)
    }

    /// The box of an exception that Falco refuses the rule for.
    #[verus_spec(r =>
        ensures
            forall|d: Definitions, depth: nat| #[trigger] comes_so(r, d, depth, of_any()),
    )]
    fn closed(&self, text: &str, at: ByteSpan) -> Predicate {
        let of = Cannot::new("exceptions", Why::Closed, Kind::Refused);
        let part = Term::text(text);
        let args = vec![Argument::Of(part)];
        proof_decl! { let ghost given = args@; }
        let r = host::host(&of, args, self.here(at));
        proof! {
            assert(given =~= seq![Argument::Of(part)]);
            assert forall|d: Definitions, depth: nat| #[trigger] comes_so(r, d, depth, of_any()) by {
                assert forall|q: Asked, w: World, here: Scope, room: Room|
                    #![trigger speaks_of(q, w, here), fits(room, depth)]
                    speaks_of(q, w, here) && q.rule == d && fits(room, depth) implies
                    comes(w, r, here, |b: bool| of_any()(q, room, b)) by {
                    let vs = seq![Value::Str(text@)];
                    lemma_text_worth(w, part, here, text@);
                    assert(all_argued(w, given, here, vs));
                    lemma_comes_wider(w, r, here, |b: bool| host_says(q, beyond(of), vs, b), |b: bool| of_any()(q, room, b));
                }
            }
        }
        r
    }
}

/// The condition of a macro, and where it is from: the rule, or the file of
/// Falco's default rules that has it.
#[verus_spec(r =>
    ensures
        match macro_text(*d, name@) {
            Some(of) => r matches Some((it, _)) && it@ == of,
            None => r is None,
        },
)]
fn macro_of<'d>(d: &'d Definitions, name: &str) -> Option<(&'d str, &'d str)> {
    if name == opentide_falco::TUNED_RULE {
        return match &d.appends_to {
            Some(condition) => Some((condition, "rule")),
            None => None,
        };
    }
    if let Some(condition) = own_macro(d, name) {
        return Some((condition, "rule"));
    }
    if d.default_rules {
        default_macro_of(&d.source, name)
    } else {
        None
    }
}

/// The condition of a macro that the rule gives.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(of) => d.macros.deep_view().dom().contains(name@) && of@ == d.macros.deep_view()[name@],
            None => !d.macros.deep_view().dom().contains(name@),
        },
)]
fn own_macro<'d>(d: &'d Definitions, name: &str) -> Option<&'d str> {
    d.macros.get(name).map(String::as_str)
}

/// The condition of a macro of Falco's default rules for a source, and the file
/// that has it.
// unproved(vendor): the default rules are Falco's
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match meaning::default_macro(source@, name@) {
            Some(of) => r matches Some((it, _)) && it@ == of,
            None => r is None,
        },
)]
fn default_macro_of(source: &str, name: &str) -> Option<(&'static str, &'static str)> {
    let catalog: &'static Catalog = Catalog::cached();
    catalog
        .macros
        .get(name)
        .filter(|m| m.source == source)
        .map(|m| (m.condition.as_str(), m.origin.as_str()))
}

/// The lists of a rule as Falco loads them, made once for its conditions.
#[verus_verify(external_body)]
struct Listed {
    lists: opentide_falco::Lists,
}

#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        lists_of(r) == *d,
)]
fn listed(d: &Definitions) -> Listed {
    Listed {
        lists: opentide_falco::Lists::new(d.default_rules, &d.lists),
    }
}

/// The tree of a condition as Falco reads it with these lists, how far on its
/// places are, and the names of the lists that were read for it.
// unproved(library): `opentide-falco` reads a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok((ast, shift, _)) => condition_in(lists_of(*lists), text@) == Some((ast, shift as nat)),
            Err(_) => condition_in(lists_of(*lists), text@) is None,
        },
)]
fn parsed(lists: &Listed, text: &str) -> Result<(Expr, usize, Vec<String>), Refused> {
    opentide_falco::condition_and_lists(text, &lists.lists).map_err(|error| {
        let at = text.floor_char_boundary(error.offset);
        Refused::Syntax(Some(ByteSpan::new(at, at)), error.message)
    })
}

/// The tree of a condition that is one by itself, no fragment of another, and
/// the names of the lists that were read for it.
#[verus_spec(r =>
    ensures
        match condition_in(lists_of(*lists), text@) {
            Some((of, shift)) if shift == 0 => r matches Some((it, _)) && it == of,
            _ => r is None,
        },
)]
fn alone(lists: &Listed, text: &str) -> Option<(Expr, Vec<String>)> {
    match parsed(lists, text) {
        Ok((ast, 0, read)) => Some((ast, read)),
        _ => None,
    }
}

/// Whether the condition a fragment is appended to can be read as one
/// part of it.
#[verus_spec(r =>
    requires
        lists_of(*lists) == *d,
    ensures
        r == stays_whole(*d, fragment@),
)]
fn stands_alone(d: &Definitions, lists: &Listed, fragment: &str) -> bool {
    if joins_with_or(fragment) {
        return true;
    }
    match &d.appends_to {
        Some(condition) => match alone(lists, condition) {
            Some((ast, _)) => !matches!(ast, Expr::Or(..)),
            None => false,
        },
        None => false,
    }
}

/// Why the parts that Falco joins cannot be read apart, as the name of the box
/// that the whole rule then is.
#[verus_spec(r =>
    requires
        lists_of(*lists) == *d,
    ensures
        match r {
            Some(name) => {
                ||| name@ == "lists"@ && !plain_lists(*d)
                ||| name@ == "exceptions"@ && plain_lists(*d) && !all_stay_apart(*d)
            },
            None => plain_lists(*d) && all_stay_apart(*d),
        },
)]
fn read_apart(d: &Definitions, lists: &Listed) -> Option<&'static str> {
    if !lists_are_plain(d) {
        return Some("lists");
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= d.exceptions@.len(),
            lists_of(*lists) == *d,
            plain_lists(*d),
            forall|k: int| 0 <= k < i ==> meaning::stays_apart(*d, #[trigger] d.exceptions@[k]),
        decreases d.exceptions@.len() - i
    ))]
    while i < d.exceptions.len() {
        if !stays_apart(lists, &d.exceptions[i]) {
            return Some("exceptions");
        }
        i += 1;
    }
    None
}

/// Whether the text of an exception, where it has one, stays one part of what
/// it is joined into.
#[verus_spec(r =>
    ensures
        r == meaning::stays_apart(lists_of(*lists), *of),
)]
fn stays_apart(lists: &Listed, of: &Exception) -> bool {
    match written(of) {
        Ok(Some(text)) => {
            let mut negated = "not ".to_owned();
            negated.push_str(&text);
            matches!(alone(lists, &negated), Some((Expr::Not(..), _)))
        }
        _ => true,
    }
}

/// Whether each of the rule's own lists has a plain name.
#[verus_spec(r =>
    ensures
        r == plain_lists(*d),
)]
fn lists_are_plain(d: &Definitions) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= d.lists@.len(),
            forall|k: int| 0 <= k < i ==> meaning::plain_name((#[trigger] d.lists@[k]).0@),
        decreases d.lists@.len() - i
    ))]
    while i < d.lists.len() {
        if !is_plain(d.lists[i].0.as_str()) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a list's name is plain.
#[verus_spec(r =>
    ensures
        r == meaning::plain_name(name@),
)]
fn is_plain(name: &str) -> bool {
    if name.is_empty() || name == "and" || name == "or" || name == "not" {
        return false;
    }
    let all = letters(name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == name@,
            forall|k: int| 0 <= k < i ==> !meaning::parts_words(#[trigger] all@[k]),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if matches!(all[i], ' ' | '\t' | '\n' | '\r' | '\u{8}' | '(' | ')') {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a fragment joins its condition with `or`.
#[verus_spec(r =>
    ensures
        r == meaning::joins_with_or(fragment@),
)]
fn joins_with_or(fragment: &str) -> bool {
    let all = letters(fragment);
    let mut i = 0;
    proof! { assert(all@.skip(0) =~= fragment@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == fragment@,
            meaning::past_blanks(all@.skip(i as int)) == meaning::past_blanks(fragment@),
        ensures
            i <= all@.len(),
            meaning::past_blanks(fragment@) == all@.skip(i as int),
        decreases all@.len() - i
    ))]
    while i < all.len() && matches!(all[i], ' ' | '\t' | '\u{8}' | '\r' | '\n') {
        proof! { assert(all@.skip(i as int).skip(1) =~= all@.skip(i + 1)); }
        i += 1;
    }
    all.len() - i >= 2 && all[i] == 'o' && all[i + 1] == 'r'
}

/// What a module says it read of the context.
#[verus_verify(external_body)]
fn as_used(kind: &str, name: &str) -> String {
    format!("{kind}::{name}")
}

verus! {

/// An exception, settled and turned, comes to that it does not hold.
proof fn lemma_not_excepted(
    r: Predicate,
    settled: Predicate,
    of: Predicate,
    d: Definitions,
    exception: Exception,
)
    requires
        comes_so(of, d, 0, of_exception(exception, false)),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                of.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                settled.formal(),
                *q,
            )),
    ensures
        comes_so(r, d, 0, of_exception(exception, true)),
{
    let (had, has) = (of_exception(exception, false), of_exception(exception, true));
    assert forall|q: Asked, w: World, at: Scope, room: Room|
        #![trigger speaks_of(q, w, at), fits(room, 0)]
        speaks_of(q, w, at) && q.rule == d && fits(room, 0) implies comes(
        w,
        r,
        at,
        |b: bool| has(q, room, b),
    ) by {
        assert(comes(w, of, at, |b: bool| had(q, room, b)));
        lemma_negated(r, settled, of, w, at, |b: bool| had(q, room, b), |b: bool| has(q, room, b));
    }
}

/// One exception more.
proof fn lemma_one_exception_more(
    before: Seq<Predicate>,
    had: Seq<int>,
    of: Seq<Predicate>,
    which: Seq<int>,
    d: Definitions,
    n: nat,
)
    requires
        n < d.exceptions@.len(),
        are_exceptions(before, had, d, n),
        ({
            &&& of == before
            &&& which == had
            &&& exception_text(d.exceptions@[n as int]) is Nothing
        }) || ({
            &&& of.len() == before.len() + 1
            &&& of == before.push(of.last())
            &&& which == had.push(n as int)
            &&& comes_so(of.last(), d, 0, of_exception(d.exceptions@[n as int], true))
        }),
    ensures
        are_exceptions(of, which, d, n + 1),
{
    if which != had {
        assert(which.last() == n as int);
        assert forall|i: int| 0 <= i < n + 1 && !which.contains(i) implies exception_text(
            #[trigger] d.exceptions@[i],
        ) is Nothing by {
            assert(which.contains(n as int));
            if had.contains(i) {
                let k = choose|k: int| 0 <= k < had.len() && had[k] == i;
                assert(which[k] == i);
            }
        }
    }
}

/// One plan is found by its name.
proof fn lemma_member_of_one(name: Word, of: formal::Json)
    ensures
        member(seq![(name, of)], name) == Some(of),
{
    reveal_with_fuel(member, 2);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_macro_is_read_where_it_stands() {
        let d = Definitions {
            source: "syscall".to_owned(),
            macros: BTreeMap::from([("shell".to_owned(), "proc.name = sh".to_owned())]),
            lists: Vec::new(),
            exceptions: Vec::new(),
            appends_to: None,
            default_rules: true,
            complete: false,
        };
        assert_eq!(own_macro(&d, "shell"), Some("proc.name = sh"));
        assert_eq!(own_macro(&d, "open_write"), None);
        assert!(default_macro_of("syscall", "open_write").is_some());
        assert_eq!(default_macro_of("k8s_audit", "open_write"), None);
        assert_eq!(default_macro_of("syscall", "shell"), None);
    }

    #[test]
    fn the_lists_loaded_are_those_of_the_definitions() {
        let own = Definitions {
            lists: vec![("mine".to_owned(), vec!["a".to_owned(), "b".to_owned()])],
            ..Definitions::default()
        };
        let none = Definitions {
            default_rules: false,
            ..own.clone()
        };
        let read = |d: &Definitions, text| alone(&listed(d), text).map(|(_, read)| read);
        let lists =
            |names: &[&str]| Some(names.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>());
        for d in [&own, &none] {
            assert_eq!(read(d, "proc.name in (mine)"), lists(&["mine"]));
        }
        // `shell_binaries` is a list of Falco's default rules.
        let text = "proc.name in (shell_binaries)";
        assert_eq!(read(&own, text), lists(&["shell_binaries"]));
        assert_eq!(read(&none, text), lists(&[]));
    }

    #[test]
    fn a_tree_alone_is_of_a_condition_that_is_no_fragment() {
        let lists = listed(&Definitions::default());
        let tree = alone(&lists, "proc.name = a").map(|(tree, _)| tree);
        assert!(matches!(tree, Some(Expr::Binary { .. })), "{tree:?}");
        for none in ["and proc.name = a", "or proc.name = a", "proc.name =", ""] {
            assert!(alone(&lists, none).is_none(), "{none}");
        }
    }

    #[test]
    fn the_default_rules_lists_have_plain_names() {
        let names = &Catalog::cached().list_order;
        assert!(!names.is_empty());
        for name in names {
            assert!(is_plain(name), "{name}");
        }
    }

    #[test]
    fn a_plain_name_stands_only_inside_a_text() {
        for name in ["shell_binaries", "my-list.v2", "a,b", "a=b", "andx", "nots"] {
            assert!(is_plain(name), "{name}");
        }
        for name in [
            "", "and", "or", "not", "a b", "a\tb", "a\nb", "a\rb", "a\u{8}b", "a(", ")a",
        ] {
            assert!(!is_plain(name), "{name:?}");
        }
    }

    #[test]
    fn two_nots_with_only_blanks_between_are_written_twice() {
        for text in [
            "not not a",
            "not  \t\nnot(a)",
            "x and not not (a)",
            "not not not a",
            "a = \"b\" and not not c",
            "a = \"\\\"\" and not not c",
        ] {
            assert!(writes_twice(text), "{text:?}");
        }
        for text in [
            "not a and not b",
            "not (not a)",
            "not(not a)",
            "not (a) or not not",
            "not nothing",
            "a = \"not not \"",
            "a = 'x\\' not not '",
            "a = \"not\" and b",
        ] {
            assert!(!writes_twice(text), "{text:?}");
        }
    }

    #[test]
    fn a_session_of_no_text_is_made() {
        assert!(of_no_text().is_ok());
    }

    #[test]
    fn a_place_gives_the_text_written_there() {
        let text = Text::new(" proc.name = \u{e9} ", 0);
        let all = Span {
            start: 0,
            end: text.text.len(),
        };
        assert_eq!(text.of(all), "proc.name = \u{e9}");
        assert_eq!(text.at(ByteSpan::new(1, 10)), "proc.name");
        // A tree's places are further on than the text of a fragment.
        let shifted = Text::new("and a", 5);
        assert_eq!(shifted.of(Span { start: 5, end: 8 }), "and");
        assert_eq!(shifted.of(Span { start: 9, end: 40 }), "a");
    }

    #[test]
    fn a_part_is_worded_without_the_blanks_around_it() {
        // Every blank that libsinsp skips, and none that it does not.
        let text = Text::new("a and \t\r\n\u{8} b \u{c}\n and \u{a0}c", 0);
        assert_eq!(text.of(Span { start: 5, end: 16 }), "b");
        let last = Span {
            start: 15,
            end: text.text.len(),
        };
        assert_eq!(text.of(last), "and \u{a0}c");
        // The places of a fragment are shifted, the blanks of its part too.
        let shifted = Text::new("and  b ", 100);
        assert_eq!(
            shifted.of(Span {
                start: 103,
                end: 107
            }),
            "b"
        );
        // A place in the middle of a character is the character's start.
        let wide = Text::new("\u{e9}\u{65e5}\u{1f600} = \u{fc}", 0);
        assert_eq!(wide.of(Span { start: 1, end: 6 }), "\u{e9}\u{65e5}");
        assert_eq!(
            wide.of(Span {
                start: 2,
                end: wide.text.len()
            }),
            "\u{65e5}\u{1f600} = \u{fc}"
        );
    }

    #[test]
    fn what_was_read_is_worded_with_its_kind() {
        assert_eq!(as_used("list", "shells"), "list::shells");
        assert_eq!(as_used("macro", "open_write"), "macro::open_write");
    }
}
