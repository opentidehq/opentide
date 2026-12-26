//! Lucene's query syntax: what `opentide-lucene` reads as a module, for the three
//! products that take it.
//!
//! Elasticsearch and Graylog give a query to the index as it is, which answers a
//! clause by the mapping of its field. Carbon Black Cloud has a grammar of the
//! same family and fields of its own.
//!
//! A clause is true or false for every document. One of a text without a word is
//! no clause for a field that is cut into words: `a:"-" AND b:1` is `b:1` there,
//! and so is `a:\-* AND b:1` to Elasticsearch.
//!
//! What it all means are the profiles, `data/catalogs/lucene/mir/`.
//!
//! What is proved: the module of a query (`lower`) gives an event of the indices
//! exactly when the query holds for it, as `meaning` defines that, for each product
//! and for every query, event and answer of the index, where the module is as
//! drafted (`Lowered::as_drafted`) and no pattern of it had to be boxed
//! (`Lowered::unread`): a query nested deeper than a module can be is one box. A
//! query within one of ES|QL's (`held`) is true or false exactly as it holds.
//! `docs/internal/proofs.md` lists what they trust.

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_lucene::Dialect;
use opentide_lucene::reading::{self, Bit, Bound, Clause, Name, Part, Query, Role, Says};
use opentide_lucene::regexp::{Stack, Verdict, check};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, listed};
use vstd::prelude::*;

use crate::eql::value::{Literal, Reading, unread};
use crate::esql::value::{Ty, instant, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{self, Choice, Constant, Json, Op, Plan, Predicate, Term, Unknown};
use crate::glob::{self, Mark};
#[cfg(verus_keep_ghost)]
use crate::index::lemma_either;
use crate::index::{Order, Val, equal, negated, ordered, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Stands, all_stand, is_ranged, itself, stands};
use crate::kuery::{
    Mapped, ascii, beyond, boxed, boxed_of_event, has_char, indices_are_ecs, is_there, literal,
    mapped, odd_address, odd_network, one_part, same, sources, words,
};
#[cfg(verus_keep_ghost)]
use crate::kuery::{lemma_member_of_one, meaning as kibana, reads_all};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, dressed, each_says, lemma_dressed, module_says, opens, plainly, says, says_plan,
    says_term,
};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    as_known, comes_to, lemma_literal_comes, lemma_only_tells, lemma_settle_exact, may_be, only,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, each_worth, gives, kept as rows_kept, lemma_all_tells, lemma_any_tells, lemma_box_of,
    lemma_filter_tells, lemma_literal_tells, lemma_not_tells, lemma_plain_gives, lemma_regex_op,
    lemma_settle_tells, lemma_some_tells, lemma_tests_tell, lemma_text_worth, of_event, one_meets,
    second, tells, there, true_when, worth,
};
use crate::words::{Case, Dialect as Grammar, Span, Truth};

mod carbon_black;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod tree;

#[cfg(verus_keep_ghost)]
use meaning::{
    Asked, Edge, End, Reads, brackets, clause, crowded, end_of, field_of, gone, holds, lacking,
    list_shown, no_clause, said, shown, some_are, some_lack, undecided, unstated, value_of,
    words_in, words_of_clauses,
};
use tree::{Is, Node};
#[cfg(verus_keep_ghost)]
use tree::{joined, lemma_joined, lemma_node, named, node_said, saids};

/// The profile of a product: its own file, and the operators all three share.
fn read(name: &str, own: &str) -> Result<Profile, Wrong> {
    let shared = opentide_dataset::text!("data/catalogs/lucene/mir/operators.toml");
    let header = format!("profile = \"{name}\"\nlanguage = \"lucene\"\n");
    Profile::read(&[own, &format!("{header}{shared}")])
}

static ELASTIC: LazyLock<Profile> = LazyLock::new(|| {
    let own = opentide_dataset::text!("data/catalogs/lucene/mir/elastic.toml");
    read("lucene/1", own).unwrap_or_else(|wrong| unreachable!("a test reads it: {wrong}"))
});

static GRAYLOG: LazyLock<Profile> = LazyLock::new(|| {
    let own = opentide_dataset::text!("data/catalogs/lucene/mir/graylog.toml");
    read("lucene_graylog/1", own).unwrap_or_else(|wrong| unreachable!("a test reads it: {wrong}"))
});

static CARBON_BLACK: LazyLock<Profile> = LazyLock::new(|| {
    let own = opentide_dataset::text!("data/catalogs/lucene/mir/carbon_black.toml");
    read("lucene_carbon_black/1", own)
        .unwrap_or_else(|wrong| unreachable!("a test reads it: {wrong}"))
});

/// What the language means for a product.
// unproved(library): std reads a profile when it is first asked for
#[must_use]
#[verus_verify(external_body)]
pub fn profile(dialect: Dialect) -> &'static Profile {
    match dialect {
        Dialect::Elastic | Dialect::Esql { .. } => &ELASTIC,
        Dialect::Graylog => &GRAYLOG,
        Dialect::CarbonBlack => &CARBON_BLACK,
    }
}

/// What a query is read in.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default)]
pub struct Context<'c> {
    /// The indices it reads; `events` when nobody says.
    pub indices: &'c [&'c str],
    /// Which product reads it.
    pub dialect: Dialect,
}

/// Why an optional clause is left out.
#[verus_verify]
const IDLE: &str = "beside a required clause it changes only the score";

/// A query as a module: the events of its indices that its tree holds for.
///
/// # Errors
///
/// When it does not parse, or has no clause.
#[verus_spec(r =>
    ensures
        // It refuses only a text that does not parse, has no clause or is too long.
        r matches Err(why) ==> tree_of(source@, context.dialect) is None || why is Long || why
            is Empty && tree_of(source@, context.dialect) == Some(None::<Part>),
        tree_of(source@, context.dialect) is None ==> r is Err,
        tree_of(source@, context.dialect) matches Some(part) ==> {
            &&& source.len() > i32::MAX ==> r == Err::<Lowered, Refused>(Refused::Long)
            &&& source.len() <= i32::MAX && part is None ==> r == Err::<Lowered, Refused>(
                Refused::Empty,
            )
            &&& r matches Ok(it) ==> part matches Some(part) && (it.as_drafted
                && it.unread@.len() == 0 ==> {
                &&& it.module@.plans.dom().contains("main"@)
                &&& keeps(it.module@.plans["main"@], context, part)
            })
        },
)]
pub fn lower(source: &str, context: Context<'_>) -> Result<Lowered, Refused> {
    let part = parsed(source, context.dialect)?;
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let Some(part) = part else {
        return Err(Refused::Empty);
    };
    let mut s = Session::new(profile(context.dialect), source);
    if !context.indices.is_empty() {
        s.used("index".to_owned());
    }
    tell(&mut s, &part, context.dialect);
    alerting(s, context, &part)
}

/// The tree of a text: `None` where it has no clause.
// unproved(library): `opentide_lucene::reading` reads a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(part) => tree_of(source@, dialect) == Some(part),
            Err(_) => tree_of(source@, dialect) is None,
        },
)]
fn parsed(source: &str, dialect: Dialect) -> Result<Option<Part>, Refused> {
    reading::read(source, dialect).map_err(|unread| Refused::Syntax(Some(unread.at), unread.says))
}

/// Tells the session what a query's tree has: its connectives, and the optional
/// clauses that are left out.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
)]
fn tell(s: &mut Session<'_>, part: &Part, dialect: Dialect) {
    let mut idle = Vec::new();
    tree::connectives(s, &tree::read(part, dialect, &mut idle));
    proof_decl! { let ghost named = s.named(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s.named() == named,
    ))]
    for at in idle {
        s.leave_out(at, IDLE);
    }
}

/// The module of a query that is read: the events of its indices that it holds
/// for.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 && s.named().len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& keeps(it.module@.plans["main"@], context, *part)
        },
)]
fn alerting(s: Session<'_>, context: Context<'_>, part: &Part) -> Result<Lowered, Refused> {
    let lower = Lower {
        s: &s,
        at: None,
        dialect: context.dialect,
        ecs: !context.indices.is_empty() && indices_are_ecs(context.indices),
    };
    let names = sources(context.indices);
    let plan = lower.alerts(&names, part);
    proof_decl! { let ghost (named, main) = (s.named(), plan.formal()); }
    let r = s.finish_boxing(plan);
    proof! {
        assert(lower.within(context, names@));
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 && named.len() == 0 {
            let it = r->Ok_0;
            assert(named.push(("main"@, main)) =~= seq![("main"@, main)]);
            lemma_member_of_one("main"@, main);
            assert(module_says(it.module@, seq![("main"@, main)]));
            assert(it.module@.plans.dom().contains("main"@));
            assert(says_plan(main, it.module@.plans["main"@]));
        }
    }
    r
}

/// A query within a query of another language, which Elasticsearch reads: whether
/// an event meets it. `None` where it does not parse.
///
/// `call` is the place of what holds it, and `body` where its text begins, where
/// the other query writes that as it is.
#[verus_spec(r =>
    ensures
        final(s).named() == old(s).named(),
        r is None <==> tree_of(source@, Dialect::Esql { lenient: true }) is None,
        r matches Some(of) ==> forall|w: World, at: Scope|
            #![trigger may_be(w, of, at, only(as_known(found_by(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), tree_of(source@, Dialect::Esql { lenient: true })->0))))]
            admits(w.module, w.env) ==> may_be(w, of, at, only(as_known(found_by(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), tree_of(source@, Dialect::Esql { lenient: true })->0)))),
)]
pub fn held(
    s: &mut Session<'_>,
    source: &str,
    call: ByteSpan,
    body: Option<usize>,
    ecs: bool,
) -> Option<Predicate> {
    let dialect = Dialect::Esql { lenient: true };
    let Ok(part) = parsed(source, dialect) else {
        return None;
    };
    proof_decl! { let ghost read = part; }
    // One without a clause finds nothing.
    let Some(mut part) = part else {
        let r = Predicate::literal(Truth::False);
        proof! {
            assert forall|w: World, at: Scope| #![trigger may_be(w, r, at, only(as_known(found_by(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), read))))]
                admits(w.module, w.env) implies may_be(w, r, at, only(as_known(found_by(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), read)))) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, only(as_known(false))) by {
                    lemma_literal_comes(w, Truth::False, at);
                }
            }
        }
        return Some(r);
    };
    proof_decl! { let ghost first = part; }
    proof! { lemma_same_itself(part); }
    if let Some(body) = body {
        part = moved(part, body);
        tell(s, &part, dialect);
    }
    let r = met(s, &part, call, body.is_some(), ecs);
    proof! {
        lemma_same_said(first, part);
        assert forall|w: World, at: Scope| #![trigger may_be(w, r, at, only(as_known(found_by(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), read))))]
            admits(w.module, w.env) implies may_be(w, r, at, only(as_known(found_by(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), read)))) by {
            let q = asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row);
            assert(said(q, first, true) == said(q, part, true));
            assert(may_be(w, r, at, only(as_known(holds(q, part)))));
        }
    }
    Some(r)
}

/// Moves every place of a query to where its text begins in another.
#[verus_spec(r =>
    ensures
        same_says(part, r),
    decreases part,
)]
fn moved(part: Part, by: usize) -> Part {
    let at = ByteSpan {
        start: part.at.start.saturating_add(by),
        end: part.at.end.saturating_add(by),
    };
    let says = match part.says {
        Says::List { of, mixed } => Says::List {
            of: all_moved(of, by),
            mixed,
        },
        Says::Asks(name, query) => Says::Asks(name, query),
    };
    Part { at, says }
}

/// The same of each clause of a list.
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|i: int| 0 <= i < of@.len() ==> (#[trigger] of@[i]).role == r@[i].role && same_says(of@[i].part, r@[i].part),
    decreases of,
)]
fn all_moved(of: Vec<Clause>, by: usize) -> Vec<Clause> {
    let mut all: Vec<Clause> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] of@[i]).role == all@[i].role && same_says(of@[i].part, all@[i].part),
    ))]
    for clause in of {
        proof! {
            lemma_clause(of, iter.index() as int);
            assert(clause == of@[iter.index() as int]);
        }
        let whole = ByteSpan {
            start: clause.whole.start.saturating_add(by),
            end: clause.whole.end.saturating_add(by),
        };
        all.push(Clause {
            role: clause.role,
            whole,
            part: moved(clause.part, by),
        });
    }
    all
}

/// Whether an event meets a query that ES|QL holds. `placed` says whether its parts
/// have places of their own.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #![trigger may_be(w, r, at, only(as_known(holds(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), *part))))]
            admits(w.module, w.env) ==> may_be(w, r, at, only(as_known(holds(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), *part)))),
        forall|w: World, at: Scope| #![trigger true_when(w, r, at, holds(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), *part))]
            admits(w.module, w.env) ==> true_when(w, r, at, holds(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), *part)),
)]
fn met(s: &Session<'_>, part: &Part, call: ByteSpan, placed: bool, ecs: bool) -> Predicate {
    let lower = Lower {
        s,
        at: if placed { None } else { Some(call) },
        dialect: Dialect::Esql { lenient: true },
        ecs,
    };
    let of = lower.whole(part);
    let settled = Predicate::settle(of);
    // The call and what it holds are two parts, each at its own place.
    let r = settled.at(s.place(call), s.via());
    proof! {
        assert forall|w: World, at: Scope| #![trigger may_be(w, r, at, only(as_known(holds(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), *part))))]
            admits(w.module, w.env) implies may_be(w, r, at, only(as_known(holds(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), *part)))) by {
            let q = asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row);
            assert(lower.fits(q, w, at));
            assert(true_when(w, of, at, holds(q, *part)));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, only(as_known(holds(q, *part)))) by {
                lemma_dressed(r.formal(), settled.formal(), p);
                lemma_settle_exact(w, *p->Settle_0, at, holds(q, *part));
            }
        }
        assert forall|w: World, at: Scope| #![trigger true_when(w, r, at, holds(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), *part))]
            admits(w.module, w.env) implies true_when(w, r, at, holds(asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row), *part)) by {
            let q = asked_of(w, Dialect::Esql { lenient: true }, ecs, at.row);
            assert(may_be(w, r, at, only(as_known(holds(q, *part)))));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, holds(q, *part)) by {
                lemma_only_tells(w, p, at, as_known(holds(q, *part)));
            }
        }
    }
    r
}

verus! {

/// What `opentide_lucene::reading` reads a text as: `None` where it does not parse,
/// and `Some(None)` where it has no clause.
pub uninterp spec fn tree_of(source: Seq<char>, dialect: Dialect) -> Option<Option<Part>>;

/// Whether an event meets a query within one of ES|QL's: none meets one without a
/// clause.
pub closed spec fn found_by(q: Asked, of: Option<Part>) -> bool {
    match of {
        Some(part) => holds(q, part),
        None => false,
    }
}

/// Whether two trees differ in the places of their parts alone.
spec fn same_says(a: Part, b: Part) -> bool
    decreases a,
{
    match (a.says, b.says) {
        (Says::List { of: x, mixed: m }, Says::List { of: y, mixed: n }) => m == n && x@.len()
            == y@.len() && forall|i: int|
            0 <= i < x@.len() ==> (#[trigger] x@[i]).role == y@[i].role && same_says(
                x@[i].part,
                y@[i].part,
            ),
        (Says::Asks(..), _) => a.says == b.says,
        _ => false,
    }
}

/// What a clause asks is within its list.
proof fn lemma_clause(of: Vec<Clause>, i: int)
    requires
        0 <= i < of@.len(),
    ensures
        is_smaller_than_lexicographic((of@[i].part,), (of,)),
{
}

/// A tree says what it says.
proof fn lemma_same_itself(a: Part)
    ensures
        same_says(a, a),
    decreases a,
{
    if let Says::List { of, .. } = a.says {
        assert forall|i: int| 0 <= i < of@.len() implies same_says(
            (#[trigger] of@[i]).part,
            of@[i].part,
        ) by {
            lemma_same_itself(of@[i].part);
        }
    }
}

/// Nor of whether it may be no clause, or of which field.
proof fn lemma_same_gone(dialect: Dialect, a: Part, b: Part)
    requires
        same_says(a, b),
    ensures
        gone(dialect, a) == gone(dialect, b),
        forall|field: Seq<char>| #[trigger]
            lacking(dialect, a, field) == lacking(dialect, b, field),
    decreases a,
{
    if let (Says::List { of: x, .. }, Says::List { of: y, .. }) = (a.says, b.says) {
        assert forall|i: int| #![trigger x@[i]] #![trigger y@[i]] 0 <= i < x@.len() implies gone(
            dialect,
            x@[i].part,
        ) == gone(dialect, y@[i].part) && (forall|field: Seq<char>| #[trigger]
            lacking(dialect, x@[i].part, field) == lacking(dialect, y@[i].part, field)) by {
            lemma_same_gone(dialect, x@[i].part, y@[i].part);
        }
        assert forall|field: Seq<char>| #[trigger]
            lacking(dialect, a, field) == lacking(dialect, b, field) by {
            if lacking(dialect, a, field) {
                let i = choose|i: int|
                    0 <= i < x@.len() && lacking(dialect, (#[trigger] x@[i]).part, field);
                assert(lacking(dialect, y@[i].part, field));
            }
            if lacking(dialect, b, field) {
                let i = choose|i: int|
                    0 <= i < y@.len() && lacking(dialect, (#[trigger] y@[i]).part, field);
                assert(lacking(dialect, x@[i].part, field));
            }
        }
    }
}

/// Nor of whether two lists have too many such fields.
proof fn lemma_same_crowded(dialect: Dialect, x: Seq<Clause>, y: Seq<Clause>)
    requires
        x.len() == y.len(),
        forall|i: int|
            #![trigger x[i]]
            #![trigger y[i]]
            0 <= i < x.len() ==> same_says(x[i].part, y[i].part),
    ensures
        crowded(dialect, x) == crowded(dialect, y),
{
    assert forall|field: Seq<char>| #[trigger]
        some_lack(dialect, x, field) == some_lack(dialect, y, field) by {
        if some_lack(dialect, x, field) {
            let i = choose|i: int|
                0 <= i < x.len() && lacking(dialect, (#[trigger] x[i]).part, field);
            lemma_same_gone(dialect, x[i].part, y[i].part);
            assert(lacking(dialect, y[i].part, field));
        }
        if some_lack(dialect, y, field) {
            let i = choose|i: int|
                0 <= i < y.len() && lacking(dialect, (#[trigger] y[i]).part, field);
            lemma_same_gone(dialect, x[i].part, y[i].part);
            assert(lacking(dialect, x[i].part, field));
        }
    }
    if crowded(dialect, x) {
        let fields = choose|fields: Seq<Seq<char>>|
            fields.len() > 8 && #[trigger] fields.no_duplicates() && forall|k: int|
                0 <= k < fields.len() ==> some_lack(dialect, x, #[trigger] fields[k]);
        assert forall|k: int| 0 <= k < fields.len() implies some_lack(
            dialect,
            y,
            #[trigger] fields[k],
        ) by {
            assert(some_lack(dialect, x, fields[k]));
        }
        assert(fields.no_duplicates());
    }
    if crowded(dialect, y) {
        let fields = choose|fields: Seq<Seq<char>>|
            fields.len() > 8 && #[trigger] fields.no_duplicates() && forall|k: int|
                0 <= k < fields.len() ==> some_lack(dialect, y, #[trigger] fields[k]);
        assert forall|k: int| 0 <= k < fields.len() implies some_lack(
            dialect,
            x,
            #[trigger] fields[k],
        ) by {
            assert(some_lack(dialect, y, fields[k]));
        }
        assert(fields.no_duplicates());
    }
}

/// Nor of what shows a list to the product.
proof fn lemma_same_shown(a: Part, b: Part)
    requires
        same_says(a, b),
    ensures
        list_shown(a) == list_shown(b),
{
    lemma_same_words(a, b);
}

/// Nor of its words.
proof fn lemma_same_words(a: Part, b: Part)
    requires
        same_says(a, b),
    ensures
        words_in(a) == words_in(b),
    decreases a, 0nat,
{
    if let (Says::List { of: x, .. }, Says::List { of: y, .. }) = (a.says, b.says) {
        lemma_same_clauses(x, y, x@.len());
    }
}

/// The same of the clauses of a list.
proof fn lemma_same_clauses(x: Vec<Clause>, y: Vec<Clause>, n: nat)
    requires
        x@.len() == y@.len(),
        forall|i: int|
            #![trigger x@[i]]
            #![trigger y@[i]]
            0 <= i < x@.len() ==> x@[i].role == y@[i].role && same_says(x@[i].part, y@[i].part),
    ensures
        words_of_clauses(x, n) == words_of_clauses(y, n),
    decreases x, n,
{
    if 0 < n <= x@.len() {
        lemma_clause(x, n - 1);
        lemma_same_clauses(x, y, (n - 1) as nat);
        assert(x@[n - 1].role == y@[n - 1].role);
        lemma_same_words(x@[n - 1].part, y@[n - 1].part);
    }
}

/// The places of a query's parts change nothing of what it means.
#[verifier::spinoff_prover]
proof fn lemma_same_said(a: Part, b: Part)
    requires
        same_says(a, b),
    ensures
        forall|q: Asked, top: bool| #[trigger] said(q, a, top) == said(q, b, top),
        forall|dialect: Dialect| #[trigger] gone(dialect, a) == gone(dialect, b),
    decreases a,
{
    // What shows a list is the same (`lemma_same_shown`), and so is what a clause
    // asks and which lists nobody states (`lemma_same_list`), whatever they are.
    hide(list_shown);
    hide(clause);
    hide(unstated);
    hide(some_are);
    hide(gone);
    assert forall|dialect: Dialect| #[trigger] gone(dialect, a) == gone(dialect, b) by {
        lemma_same_gone(dialect, a, b);
    }
    if let (Says::List { of: x, mixed }, Says::List { of: y, .. }) = (a.says, b.says) {
        lemma_same_shown(a, b);
        assert forall|i: int|
            #![trigger x@[i]]
            #![trigger y@[i]]
            0 <= i < x@.len() implies x@[i].role == y@[i].role && (forall|q: Asked, top: bool|
         #[trigger]
            said(q, x@[i].part, top) == said(q, y@[i].part, top)) by {
            lemma_same_said(x@[i].part, y@[i].part);
        }
        assert forall|q: Asked, top: bool| #[trigger] said(q, a, top) == said(q, b, top) by {
            lemma_same_list(q, x@, y@, mixed, top);
            assert forall|i: int|
                #![trigger x@[i]]
                #![trigger y@[i]]
                0 <= i < x@.len() implies said(q, x@[i].part, false) == said(
                q,
                y@[i].part,
                false,
            ) by {}
        }
    }
}

/// The same of a list, whose clauses each say the same.
proof fn lemma_same_list(q: Asked, x: Seq<Clause>, y: Seq<Clause>, mixed: bool, top: bool)
    requires
        x.len() == y.len(),
        forall|i: int|
            #![trigger x[i]]
            #![trigger y[i]]
            0 <= i < x.len() ==> x[i].role == y[i].role && same_says(x[i].part, y[i].part),
    ensures
        some_are(x, Role::Must) == some_are(y, Role::Must),
        some_are(x, Role::Should) == some_are(y, Role::Should),
        unstated(q.dialect, x, mixed, top) == unstated(q.dialect, y, mixed, top),
{
    lemma_same_crowded(q.dialect, x, y);
    assert forall|i: int| #![trigger x[i]] #![trigger y[i]] 0 <= i < x.len() implies gone(
        q.dialect,
        x[i].part,
    ) == gone(q.dialect, y[i].part) by {
        lemma_same_gone(q.dialect, x[i].part, y[i].part);
    }
}

/// What a query is asked of where a module reads a row of its indices.
pub closed spec fn asked_of(w: World, dialect: Dialect, ecs: bool, row: Record) -> Asked {
    Asked { env: w.env, own: w.module.tokenizers, dialect, ecs, now: w.run.now, row }
}

/// Whether a plan gives, in every run, the events of a query's indices that the
/// query holds for, in their order. It stops only where the reading of the indices
/// does.
pub closed spec fn keeps(p: means::Plan, context: Context<'_>, part: Part) -> bool {
    let ecs = context.indices@.len() > 0 && kibana::hold_ecs(context.indices@);
    p matches means::Plan::Filter { input, .. } && reads_all(
        *input,
        kibana::sources(context.indices@),
    ) && forall|w: World, at: Scope|
        admits(w.module, w.env) ==> #[trigger] table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows_kept(rows, |row: Record| holds(asked_of(w, context.dialect, ecs, row), part)),
            ),
        }
}

} // verus!

/// How the index keeps the values of a field.
#[verus_verify]
pub enum Kept {
    /// Whole, as values of a type.
    Whole(Ty),
    /// Whole, as a text of a `wildcard` field.
    Wildcard,
    /// Whole, as the one text of a `constant_keyword` field.
    Constant,
    /// As a text in lower case, asked in lower case.
    Folded,
    /// Cut into words.
    Words,
    /// As a time asked in the one format of Graylog's own.
    Stamp,
    /// A number that the index rounds, which is asked whole with its value.
    Rounded,
    /// Of the index and not of the event, or a field that holds others: the event
    /// has no column for it, so a clause is asked whole of the event.
    Other,
}

/// What Graylog's own schema says of a field.
#[verus_verify]
pub enum Schemed {
    /// Illuminate cuts it into words.
    Cut,
    /// Illuminate keeps it in lower case.
    Lowered,
    /// As it is.
    Plain,
}

/// What Lucene does with a regular expression.
#[verus_verify]
pub enum Taken {
    /// It takes it.
    Yes,
    /// It refuses it, and the search goes on without it.
    No,
    /// It finds it too complex, or that is not checked.
    Unsure,
}

/// How the index reads a text beside a date that no format of ours reads.
#[verus_verify]
pub enum Loose {
    /// As a number of milliseconds.
    Millis(i64),
    /// As a time in some way that is not followed.
    Index,
    /// As none.
    Never,
}

/// What a text is to a field: a literal, and what it may stand for. `None` for
/// nothing the field has, which the clause finds nothing for.
type Read = Option<(Literal, Vec<Reading>)>;

/// An end of a range, where it has one: how a value stands to it.
type Ending = Option<(Order, Read)>;

/// A field that a clause names.
#[verus_verify]
struct Field {
    /// Its value.
    of: Term,
    /// Its name.
    name: String,
    /// How it is kept.
    kept: Kept,
    /// How else it may be, where that is open.
    or: Option<(Kept, Unknown)>,
}

/// Whether a clause is one, for a field that may be cut into words.
#[verus_verify]
enum Firm {
    /// It is.
    Always,
    /// It is not.
    Never,
    /// It is not where the field is cut into words, which is open.
    Unless(Field),
}

/// One more of each of some open values, where no one of the same name is there.
#[verus_spec(
    ensures
        forall|q: Asked| #[trigger] some_left(q, final(to)@) == (some_left(q, old(to)@) || some_left(q, more@)),
)]
fn add_all(to: &mut Vec<Unknown>, more: &[Unknown]) {
    let mut i = 0;
    proof! {
        assert forall|q: Asked| !#[trigger] some_left(q, more@.take(0)) by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= more.len(),
            forall|q: Asked| #[trigger] some_left(q, to@) == (some_left(q, old(to)@) || some_left(q, more@.take(i as int))),
        decreases more.len() - i
    ))]
    while i < more.len() {
        let why = &more[i];
        let (mut k, mut there) = (0, false);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= to.len(),
                there ==> exists|j: int| 0 <= j < to@.len() && (#[trigger] to@[j]).name() == why.name(),
            decreases to.len() - k
        ))]
        while k < to.len() {
            if same(&to[k].id, &why.id) {
                proof! { assert(to@[k as int].name() == why.name()); }
                there = true;
            }
            k += 1;
        }
        proof_decl! { let ghost before = to@; }
        if !there {
            to.push(Unknown::new(&why.id, &why.reason));
        }
        proof! {
            assert forall|q: Asked| #[trigger] some_left(q, to@) == (some_left(q, old(to)@) || some_left(q, more@.take(i + 1))) by {
                let (taken, now) = (more@.take(i as int), more@.take(i + 1));
                let last = !second(q.env, why.name());
                assert(some_left(q, now) == (some_left(q, taken) || last)) by {
                    if some_left(q, now) {
                        let j = choose|j: int| 0 <= j < now.len() && !second(q.env, (#[trigger] now[j]).name());
                        if j < i {
                            assert(taken[j] == now[j]);
                        }
                    }
                    if some_left(q, taken) {
                        let j = choose|j: int| 0 <= j < taken.len() && !second(q.env, (#[trigger] taken[j]).name());
                        assert(now[j] == taken[j]);
                    }
                    if last {
                        assert(now[i as int] == *why);
                    }
                }
                assert(some_left(q, to@) == (some_left(q, before) || last)) by {
                    if some_left(q, to@) {
                        let j = choose|j: int| 0 <= j < to@.len() && !second(q.env, (#[trigger] to@[j]).name());
                        if j < before.len() {
                            assert(before[j] == to@[j]);
                        }
                    }
                    if some_left(q, before) {
                        let j = choose|j: int| 0 <= j < before.len() && !second(q.env, (#[trigger] before[j]).name());
                        assert(to@[j] == before[j]);
                    }
                    if last {
                        if there {
                            let j = choose|j: int| 0 <= j < to@.len() && (#[trigger] to@[j]).name() == why.name();
                            assert(!second(q.env, to@[j].name()));
                        } else {
                            assert(to@[before.len() as int].name() == why.name());
                        }
                    }
                }
            }
        }
        i += 1;
    }
    proof! { assert(more@.take(more@.len() as int) =~= more@); }
}

/// Whether a part of the tree is a clause: surely, or where the index has not
/// one of some fields cut into words; and the same of each part in it.
#[verus_verify]
struct Sure {
    always: bool,
    open: Vec<Unknown>,
    of: Vec<Sure>,
}

#[verus_verify]
struct Lower<'l, 'q> {
    s: &'l Session<'q>,
    /// The one place of all its parts, where they have none of their own.
    at: Option<ByteSpan>,
    dialect: Dialect,
    /// Whether every index holds documents of ECS.
    ecs: bool,
}

verus! {

/// What a predicate says of a query's event.
#[cfg(verus_keep_ghost)]
type Holds = spec_fn(Asked) -> bool;

/// Whether a reading is the one that the meaning has.
spec fn read_as(r: Read, of: Reads) -> bool {
    match (r, of) {
        (Some((is, all)), Some((of, stand))) => is.means() == of && all_stand(all@, stand),
        (None, None) => true,
        _ => false,
    }
}

/// The same of an end of a range.
spec fn ends_as(r: Ending, of: Edge) -> bool {
    match (r, of) {
        (Some((order, r)), Some((o, of))) => order == o && read_as(r, of),
        (None, None) => true,
        _ => false,
    }
}

/// Whether the index has not one of some fields cut into words.
spec fn some_left(q: Asked, open: Seq<Unknown>) -> bool {
    exists|k: int| 0 <= k < open.len() && !second(q.env, (#[trigger] open[k]).name())
}

impl Sure {
    /// Whether it says that the part is a clause.
    spec fn is_a_clause(self, q: Asked) -> bool {
        self.always || some_left(q, self.open@)
    }
}

impl Field {
    /// How it is kept, as the environment decides.
    spec fn is_kept(self, q: Asked) -> Kept {
        match self.or {
            Some((other, why)) if second(q.env, why.name()) => other,
            _ => self.kept,
        }
    }
}

impl Lower<'_, '_> {
    /// Whether a query is asked in the world a module is read in, by who reads it
    /// here.
    spec fn reads(self, q: Asked, w: World) -> bool {
        &&& q.env == w.env
        &&& q.own == w.module.tokenizers
        &&& admits(w.module, w.env)
        &&& q.dialect == self.dialect
        &&& q.ecs == self.ecs
        &&& q.now == w.run.now
    }

    /// The same of a row that the module reads.
    spec fn fits(self, q: Asked, w: World, at: Scope) -> bool {
        self.reads(q, w) && q.row == at.row
    }

    /// Whether this is what lowers a query of some indices.
    spec fn within(self, context: Context<'_>, names: Seq<String>) -> bool {
        &&& self.dialect == context.dialect
        &&& self.ecs == (context.indices@.len() > 0 && kibana::hold_ecs(context.indices@))
        &&& views(names) == kibana::sources(context.indices@)
    }

    /// Whether this says of a part of the tree, and of each part in it, when it is
    /// a clause.
    spec fn weighs(self, sure: Sure, node: Node<'_>) -> bool
        decreases node,
    {
        &&& forall|q: Asked, w: World| #[trigger]
            self.reads(q, w) ==> sure.is_a_clause(q) == (node_said(q, node) is Some)
        &&& match node.is {
            Is::All(of) => sure.of@.len() == of@.len() && forall|i: int|
                0 <= i < of@.len() ==> self.weighs(#[trigger] sure.of@[i], of@[i]),
            Is::Any(of) => sure.of@.len() == of@.len() && forall|i: int|
                0 <= i < of@.len() ==> self.weighs(#[trigger] sure.of@[i], of@[i]),
            Is::Not(of) => sure.of@.len() == 1 && self.weighs(sure.of@[0], *of),
            _ => true,
        }
    }

    /// The same of each of some.
    spec fn weighs_each(self, sures: Seq<Sure>, of: Seq<Node<'_>>) -> bool {
        sures.len() == of.len() && forall|i: int|
            0 <= i < of.len() ==> self.weighs(#[trigger] sures[i], of[i])
    }

    /// What says the same of every row is right for it too.
    proof fn lemma_same(self, made: Predicate, is: Holds, other: Holds)
        requires
            self.right(made, is),
            forall|q: Asked, w: World| #[trigger] self.reads(q, w) ==> is(q) == other(q),
        ensures
            self.right(made, other),
    {
        assert forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) implies true_when(w, made, at, other(q)) by {
            assert(self.reads(q, w));
            assert(true_when(w, made, at, is(q)));
        }
    }

    /// Whether a predicate is true exactly when the query says.
    spec fn right(self, made: Predicate, is: Holds) -> bool {
        forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) ==> true_when(w, made, at, is(q))
    }

    /// Whether what a predicate says is the same truth value of every event.
    spec fn is_flat(self, flat: Option<bool>, is: Holds) -> bool {
        flat matches Some(plain) ==> forall|q: Asked, w: World| #[trigger]
            self.reads(q, w) ==> is(q) == plain
    }

    /// The same of each of some.
    spec fn each_right(self, made: Seq<Predicate>, is: spec_fn(Asked, int) -> bool) -> bool {
        forall|i: int, q: Asked, w: World, at: Scope|
            0 <= i < made.len() && #[trigger] self.fits(q, w, at) ==> true_when(
                w,
                #[trigger] made[i],
                at,
                is(q, i),
            )
    }

    /// Whether terms have these values.
    spec fn shows(self, terms: Seq<Term>, values: spec_fn(Asked) -> Seq<Value>) -> bool {
        forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) ==> values(q).len() == terms.len() && forall|i: int|
                0 <= i < terms.len() ==> plainly((#[trigger] terms[i]).formal()) && worth(
                    w,
                    terms[i],
                    at,
                    values(q)[i],
                )
    }

    /// Whether a term is a field's value.
    spec fn reaches(self, of: Term, name: Seq<char>) -> bool {
        &&& plainly(of.formal())
        &&& forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) ==> worth(w, of, at, value_of(q, name))
    }

    /// Whether a field is as the meaning has it.
    spec fn knows(self, field: Field) -> bool {
        &&& self.reaches(field.of, field.name@)
        &&& forall|q: Asked, w: World| #[trigger]
            self.reads(q, w) ==> meaning::kept(q, field.name@) == field.is_kept(q)
        &&& field.or matches Some((other, _)) ==> field.kept == Kept::Whole(Ty::Unknown) && (
        other is Words || other is Folded)
    }

    /// `all` of some.
    proof fn lemma_all(self, made: Seq<Predicate>, r: Predicate, is: spec_fn(Asked, int) -> bool)
        requires
            self.each_right(made, is),
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                    made,
                    ps,
                )),
        ensures
            self.right(r, |q: Asked| forall|i: int| 0 <= i < made.len() ==> #[trigger] is(q, i)),
    {
        assert forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) implies true_when(
            w,
            r,
            at,
            forall|i: int| 0 <= i < made.len() ==> #[trigger] is(q, i),
        ) by {
            let hold = Seq::new(made.len(), |i: int| is(q, i));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                forall|i: int| 0 <= i < made.len() ==> #[trigger] is(q, i),
            ) by {
                let ps = p->All_0;
                assert forall|i: int| 0 <= i < ps.len() implies tells(
                    w,
                    #[trigger] ps[i],
                    at,
                    hold[i],
                ) by {
                    assert(says(made[i].formal(), ps[i]));
                    assert(true_when(w, made[i], at, is(q, i)));
                }
                lemma_all_tells(w, ps, at, hold);
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (forall|i: int|
                    0 <= i < made.len() ==> #[trigger] is(q, i))) by {
                    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
                        assert forall|i: int| 0 <= i < made.len() implies #[trigger] is(q, i) by {
                            assert(hold[i]);
                        }
                    }
                }
            }
        }
    }

    /// `any` of some.
    proof fn lemma_any(self, made: Seq<Predicate>, r: Predicate, is: spec_fn(Asked, int) -> bool)
        requires
            self.each_right(made, is),
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                    made,
                    ps,
                )),
        ensures
            self.right(r, |q: Asked| exists|i: int| 0 <= i < made.len() && #[trigger] is(q, i)),
    {
        assert forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) implies true_when(
            w,
            r,
            at,
            exists|i: int| 0 <= i < made.len() && #[trigger] is(q, i),
        ) by {
            let hold = Seq::new(made.len(), |i: int| is(q, i));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                exists|i: int| 0 <= i < made.len() && #[trigger] is(q, i),
            ) by {
                let ps = p->Any_0;
                assert forall|i: int| 0 <= i < ps.len() implies tells(
                    w,
                    #[trigger] ps[i],
                    at,
                    hold[i],
                ) by {
                    assert(says(made[i].formal(), ps[i]));
                    assert(true_when(w, made[i], at, is(q, i)));
                }
                lemma_any_tells(w, ps, at, hold);
                if exists|i: int| 0 <= i < made.len() && #[trigger] is(q, i) {
                    let i = choose|i: int| 0 <= i < made.len() && #[trigger] is(q, i);
                    assert(hold[i]);
                }
            }
        }
    }

    /// One more of some.
    proof fn lemma_push(
        self,
        made: Seq<Predicate>,
        one: Predicate,
        is: spec_fn(Asked, int) -> bool,
        last: Holds,
    )
        requires
            self.each_right(made, is),
            self.right(one, last),
            forall|q: Asked, w: World| #[trigger]
                self.reads(q, w) ==> is(q, made.len() as int) == last(q),
        ensures
            self.each_right(made.push(one), is),
    {
        assert forall|i: int, q: Asked, w: World, at: Scope|
            0 <= i < made.push(one).len() && #[trigger] self.fits(q, w, at) implies true_when(
            w,
            #[trigger] made.push(one)[i],
            at,
            is(q, i),
        ) by {
            if i < made.len() {
                assert(made.push(one)[i] == made[i]);
            } else {
                assert(self.reads(q, w));
            }
        }
    }
}

} // verus!

#[verus_verify]
impl Lower<'_, '_> {
    /// The events of some indices that a query holds for.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan, context: Context<'_>|
                #![trigger says_plan(r.formal(), p), self.within(context, names@)]
                says_plan(r.formal(), p) && self.within(context, names@) ==> keeps(p, context, *part),
    )]
    fn alerts(&self, names: &[String], part: &Part) -> Plan {
        let all = Plan::source(names);
        let meets = self.whole(part);
        let r = all.filter(meets);
        proof! {
            assert forall|p: means::Plan, context: Context<'_>|
                #![trigger says_plan(r.formal(), p), self.within(context, names@)]
                says_plan(r.formal(), p) && self.within(context, names@) implies keeps(p, context, *part) by {
                let condition = p->Filter_condition;
                assert(says(meets.formal(), condition));
                assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(w, p, at) == match table(w, *p->Filter_input, at.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(rows) => Ok::<Table, Stop>(rows_kept(rows, |row: Record| holds(asked_of(w, self.dialect, self.ecs, row), *part))),
                } by {
                    let hold = |row: Record| holds(asked_of(w, self.dialect, self.ecs, row), *part);
                    assert forall|here: Scope| #[trigger] tells(w, condition, here, hold(here.row)) by {
                        assert(self.fits(asked_of(w, self.dialect, self.ecs, here.row), w, here));
                    }
                    lemma_filter_tells(w, p, at, hold);
                }
            }
        }
        r
    }

    /// The whole query: one without a clause finds nothing.
    #[verus_spec(r =>
        ensures
            self.right(r, |q: Asked| holds(q, *part)),
    )]
    fn whole(&self, part: &Part) -> Predicate {
        let mut idle = Vec::new();
        let node = tree::read(part, self.dialect, &mut idle);
        let instead = Predicate::literal(Truth::False);
        proof! { self.lemma_literal(instead, false); }
        let sure = self.weigh(&node);
        proof_with! {Ghost(|q: Asked| false)}
        let r = self.stands(&node, &sure, instead, Some(false));
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, holds(q, *part)) by {
                assert(node_said(q, node) == meaning::said(q, *part, true));
            }
        }
        r
    }

    /// A part of the query, and `instead` where it is no clause: `flat` where that is
    /// a truth value.
    #[verus_spec(r =>
        with Ghost(is): Ghost<Holds>
        requires
            self.weighs(*sure, *node),
            self.right(instead, is),
            self.is_flat(flat, is),
        ensures
            self.right(r, |q: Asked| or(node_said(q, *node), is(q))),
        decreases *node, 1nat
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn stands(
        &self,
        node: &Node<'_>,
        sure: &Sure,
        instead: Predicate,
        flat: Option<bool>,
    ) -> Predicate {
        let made = match &node.is {
            Is::Unstated(part) => {
                let shows = shown_list(part);
                let args = vec![shows];
                proof_decl! { let ghost given = args@; }
                let r = boxed_of_event("AND, OR", args);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, or(node_said(q, *node), is(q))) by {
                        assert(worth(w, shows, at, list_shown(**part)));
                        assert(each_worth(w, given, at, seq![list_shown(**part)]));
                        assert(of_event(at.row, seq![list_shown(**part)]) =~= seq![kibana::event(at.row), list_shown(**part)]);
                    }
                }
                r
            }
            Is::Asks(name, query) => match self.firm(*name, query) {
                Firm::Always => self.asks(*name, query),
                Firm::Never => instead,
                Firm::Unless(field) => {
                    let Some((_, why)) = &field.or else {
                        return instead;
                    };
                    let of = self.has(&field, &field.kept, query);
                    let r = Predicate::open(why, of, instead);
                    proof! { self.lemma_open(r, *why, of, instead, |q: Asked| meaning::has(q, field.name@, value_of(q, field.name@), field.kept, **query), is); }
                    r
                }
            },
            Is::Not(of) => {
                let (other, flat) = if let Some(is) = flat {
                    (literal_of(!is), Some(!is))
                } else {
                    (negated(instead), None)
                };
                proof! {
                    if let Some(plain) = flat {
                        self.lemma_literal(other, plain);
                        assert forall|q: Asked, w: World| #[trigger] self.reads(q, w) implies !(is(q)) == plain by {}
                    } else {
                        self.lemma_not(other, instead, is);
                    }
                }
                proof! { assert(self.weighs(sure.of@[0], **of)); }
                proof_with! {Ghost(|q: Asked| !(is(q)))}
                let one = self.stands(of, &sure.of[0], other, flat);
                let r = negated(one);
                proof! { self.lemma_not(r, one, |q: Asked| or(node_said(q, **of), !(is(q)))); }
                r
            }
            Is::All(of) => {
                if of.is_empty() {
                    return instead;
                }
                proof_with! {Ghost(is)}
                let parts = self.parts(of, &sure.of, true, instead);
                proof_decl! { let ghost all = parts@; }
                let r = Predicate::all(parts);
                proof! {
                    let say = |q: Asked, i: int| part_said(q, of@, true, is, i);
                    self.lemma_all(all, r, say);
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, or(node_said(q, *node), is(q))) by {
                        lemma_parts(q, *node, of@, true, is);
                        let whole = forall|i: int| 0 <= i < all.len() ==> #[trigger] say(q, i);
                        assert(true_when(w, r, at, whole));
                        assert forall|i: int| #[trigger] part_said(q, of@, true, is, i) == say(q, i) by {}
                        assert forall|i: int| #[trigger] say(q, i) == part_said(q, of@, true, is, i) by {}
                        assert(whole == or(node_said(q, *node), is(q)));
                    }
                }
                r
            }
            Is::Any(of) => {
                if of.is_empty() {
                    return instead;
                }
                proof_with! {Ghost(is)}
                let parts = self.parts(of, &sure.of, false, instead);
                proof_decl! { let ghost all = parts@; }
                let r = Predicate::some_of(parts);
                proof! {
                    let say = |q: Asked, i: int| part_said(q, of@, false, is, i);
                    self.lemma_any(all, r, say);
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, or(node_said(q, *node), is(q))) by {
                        lemma_parts(q, *node, of@, false, is);
                        let whole = exists|i: int| 0 <= i < all.len() && #[trigger] say(q, i);
                        assert(true_when(w, r, at, whole));
                        assert forall|i: int| #[trigger] part_said(q, of@, false, is, i) == say(q, i) by {}
                        assert forall|i: int| #[trigger] say(q, i) == part_said(q, of@, false, is, i) by {}
                        assert(whole == or(node_said(q, *node), is(q)));
                    }
                }
                r
            }
        };
        let at = match self.at {
            Some(at) => at,
            None => node.at,
        };
        let r = made.at(self.s.place(at), self.s.via());
        proof! {
            assert forall|p: means::Predicate| says(r.formal(), p) implies says(made.formal(), p) by {
                lemma_dressed(r.formal(), made.formal(), p);
            }
        }
        r
    }

    /// The parts of a connective. One that is no clause changes nothing, and where
    /// none of them is one, the first says `instead`.
    #[verus_spec(r =>
        with Ghost(is): Ghost<Holds>
        requires
            of@.len() > 0,
            self.weighs_each(sures@, of@),
            self.right(instead, is),
        ensures
            r@.len() == of@.len(),
            self.each_right(r@, |q: Asked, i: int| part_said(q, of@, all, is, i)),
        decreases *of, 0nat
    )]
    #[expect(clippy::ptr_arg, reason = "that this ends is proved of a `Vec`")]
    fn parts(
        &self,
        of: &Vec<Node<'_>>,
        sures: &[Sure],
        all: bool,
        instead: Predicate,
    ) -> Vec<Predicate> {
        let mut parts: Vec<Predicate> = Vec::new();
        proof_decl! { let ghost say = |q: Asked, i: int| part_said(q, of@, all, is, i); }
        // What the first says where it is none: it goes by the parts after it.
        let (mut sure, mut open): (bool, Vec<Unknown>) = (false, Vec::new());
        let mut k = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= k <= of.len(),
                self.weighs_each(sures@, of@),
                forall|q: Asked, w: World| #![trigger self.reads(q, w)] self.reads(q, w) ==> (sure || some_left(q, open@)) == exists|j: int| 1 <= j < k && node_said(q, #[trigger] of@[j]) is Some,
            decreases of.len() - k
        ))]
        while k < of.len() {
            proof! { assert(self.weighs(sures@[k as int], of@[k as int])); }
            proof_decl! { let ghost (was, left) = (sure, open@); }
            sure = sure || sures[k].always;
            add_all(&mut open, &sures[k].open);
            proof! {
                assert forall|q: Asked, w: World| #![trigger self.reads(q, w)] self.reads(q, w) implies (sure || some_left(q, open@)) == exists|j: int| 1 <= j < k + 1 && node_said(q, #[trigger] of@[j]) is Some by {
                    let one = sures@[k as int];
                    assert(one.is_a_clause(q) == (node_said(q, of@[k as int]) is Some));
                    assert((was || some_left(q, left)) == exists|j: int| 1 <= j < k && node_said(q, #[trigger] of@[j]) is Some);
                    if exists|j: int| 1 <= j < k + 1 && node_said(q, #[trigger] of@[j]) is Some {
                        let j = choose|j: int| 1 <= j < k + 1 && node_said(q, #[trigger] of@[j]) is Some;
                        assert(j == k || j < k);
                    }
                }
            }
            k += 1;
        }
        let rest = if sure {
            literal_of(all)
        } else if open.is_empty() {
            proof! {
                assert forall|q: Asked, w: World| #![trigger self.reads(q, w)] self.reads(q, w) implies !some_clause(q, of@, 1) by {
                    assert(!some_left(q, open@));
                }
                self.lemma_same(instead, is, |q: Asked| if some_clause(q, of@, 1) { all } else { is(q) });
            }
            instead
        } else {
            proof_decl! { let ghost left = open@; }
            proof_with! {Ghost(is)}
            let r = self.but(open, all, instead);
            proof! {
                self.lemma_same(r, |q: Asked| if some_left(q, left) { all } else { is(q) }, |q: Asked| if some_clause(q, of@, 1) { all } else { is(q) });
            }
            r
        };
        proof! {
            if sure { self.lemma_literal(rest, all); }
            assert(self.right(rest, |q: Asked| if some_clause(q, of@, 1) { all } else { is(q) }));
        }
        proof! { assert(self.weighs(sures@[0], of@[0])); }
        proof_with! {Ghost(|q: Asked| if some_clause(q, of@, 1) { all } else { is(q) })}
        let first = self.stands(&of[0], &sures[0], rest, if sure { Some(all) } else { None });
        proof! { self.lemma_push(parts@, first, say, |q: Asked| or(node_said(q, of@[0]), if some_clause(q, of@, 1) { all } else { is(q) })); }
        parts.push(first);
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= of.len(),
                parts.len() == i,
                self.weighs_each(sures@, of@),
                say == |q: Asked, i: int| part_said(q, of@, all, is, i),
                self.each_right(parts@, say),
            decreases of.len() - i
        ))]
        while i < of.len() {
            let other = literal_of(all);
            proof! { self.lemma_literal(other, all); }
            proof! { assert(self.weighs(sures@[i as int], of@[i as int])); }
            proof_with! {Ghost(|q: Asked| all)}
            let one = self.stands(&of[i], &sures[i], other, Some(all));
            proof! { self.lemma_push(parts@, one, say, |q: Asked| or(node_said(q, of@[i as int]), all)); }
            parts.push(one);
            i += 1;
        }
        parts
    }

    /// `instead`, but where the index has not one of some fields cut into words:
    /// then what changes nothing.
    #[verus_spec(r =>
        with Ghost(is): Ghost<Holds>
        requires
            self.right(instead, is),
        ensures
            self.right(r, |q: Asked| if some_left(q, open@) { all } else { is(q) }),
    )]
    fn but(&self, open: Vec<Unknown>, all: bool, instead: Predicate) -> Predicate {
        let mut each: Vec<Predicate> = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost say = |q: Asked, i: int| if i < open@.len() { if second(q.env, open@[i].name()) { !all } else { all } } else { is(q) }; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= open.len(),
                each.len() == i,
                say == |q: Asked, i: int| if i < open@.len() { if second(q.env, open@[i].name()) { !all } else { all } } else { is(q) },
                self.each_right(each@, say),
            decreases open.len() - i
        ))]
        while i < open.len() {
            let why = &open[i];
            let (a, b) = (literal_of(all), literal_of(!all));
            let one = Predicate::open(why, a, b);
            proof! {
                self.lemma_literal(a, all);
                self.lemma_literal(b, !all);
                self.lemma_open(one, *why, a, b, |q: Asked| all, |q: Asked| !all);
                self.lemma_push(each@, one, say, |q: Asked| if second(q.env, why.name()) { !all } else { all });
            }
            each.push(one);
            i += 1;
        }
        proof! { self.lemma_push(each@, instead, say, is); }
        each.push(instead);
        proof_decl! { let ghost made = each@; }
        let r = if all {
            Predicate::some_of(each)
        } else {
            Predicate::all(each)
        };
        proof! {
            if all {
                self.lemma_any(made, r, say);
            } else {
                self.lemma_all(made, r, say);
            }
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, if some_left(q, open@) { all } else { is(q) }) by {
                assert(say(q, made.len() - 1) == is(q));
                if some_left(q, open@) {
                    let k = choose|k: int| 0 <= k < open@.len() && !second(q.env, (#[trigger] open@[k]).name());
                    assert(say(q, k) == all);
                } else {
                    assert forall|k: int| 0 <= k < open@.len() implies #[trigger] say(q, k) == !all by {
                        assert(second(q.env, open@[k].name()));
                    }
                }
            }
        }
        r
    }

    /// Whether a part of the tree is a clause, and the same of each part in it:
    /// worked out once, bottom up.
    #[verus_spec(r =>
        ensures
            self.weighs(r, *node),
        decreases *node, 0nat
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn weigh(&self, node: &Node<'_>) -> Sure {
        match &node.is {
            Is::Unstated(_) => Sure {
                always: true,
                open: Vec::new(),
                of: Vec::new(),
            },
            Is::Asks(name, query) => {
                let (mut always, mut open) = (false, Vec::new());
                match self.firm(*name, query) {
                    Firm::Always => always = true,
                    Firm::Never => {}
                    Firm::Unless(field) => match &field.or {
                        Some((_, why)) => open.push(Unknown::new(&why.id, &why.reason)),
                        None => always = true,
                    },
                }
                let r = Sure {
                    always,
                    open,
                    of: Vec::new(),
                };
                proof! {
                    assert forall|q: Asked, w: World| #![trigger self.reads(q, w)] self.reads(q, w) implies r.is_a_clause(q) == (node_said(q, *node) is Some) by {
                        assert(node_said(q, *node) == clause(q, named(*name), **query));
                        if r.open@.len() == 1 && !second(q.env, r.open@[0].name()) {
                            assert(some_left(q, r.open@));
                        }
                    }
                }
                r
            }
            Is::Not(of) => {
                let one = self.weigh(of);
                let mut open = Vec::new();
                add_all(&mut open, &one.open);
                let always = one.always;
                proof_decl! { let ghost inner = one; }
                let r = Sure {
                    always,
                    open,
                    of: vec![one],
                };
                proof! {
                    assert forall|q: Asked, w: World| #![trigger self.reads(q, w)] self.reads(q, w) implies r.is_a_clause(q) == (node_said(q, *node) is Some) by {
                        assert(inner.is_a_clause(q) == (node_said(q, **of) is Some));
                        assert(!some_left(q, Seq::<Unknown>::empty()));
                    }
                }
                r
            }
            Is::All(of) | Is::Any(of) => {
                let (mut always, mut open): (bool, Vec<Unknown>) = (false, Vec::new());
                let mut each: Vec<Sure> = Vec::new();
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= of.len(),
                        each.len() == i,
                        node.is matches Is::All(all) ==> all == *of,
                        node.is matches Is::Any(any) ==> any == *of,
                        node.is is All || node.is is Any,
                        self.weighs_each(each@, of@.take(i as int)),
                        forall|q: Asked, w: World| #![trigger self.reads(q, w)] self.reads(q, w) ==> (always || some_left(q, open@)) == exists|j: int| 0 <= j < i && node_said(q, #[trigger] of@[j]) is Some,
                    decreases of.len() - i
                ))]
                while i < of.len() {
                    let one = self.weigh(&of[i]);
                    proof_decl! { let ghost (was, left, before, last) = (always, open@, each@, one); }
                    always = always || one.always;
                    add_all(&mut open, &one.open);
                    each.push(one);
                    proof! {
                        assert(self.weighs_each(each@, of@.take(i + 1))) by {
                            assert forall|k: int| 0 <= k < i + 1 implies self.weighs(#[trigger] each@[k], of@.take(i + 1)[k]) by {
                                if k < i {
                                    assert(each@[k] == before[k]);
                                    assert(of@.take(i + 1)[k] == of@.take(i as int)[k]);
                                }
                            }
                        }
                        assert forall|q: Asked, w: World| #![trigger self.reads(q, w)] self.reads(q, w) implies (always || some_left(q, open@)) == exists|j: int| 0 <= j < i + 1 && node_said(q, #[trigger] of@[j]) is Some by {
                            assert(last.is_a_clause(q) == (node_said(q, of@[i as int]) is Some));
                            assert((was || some_left(q, left)) == exists|j: int| 0 <= j < i && node_said(q, #[trigger] of@[j]) is Some);
                            if exists|j: int| 0 <= j < i + 1 && node_said(q, #[trigger] of@[j]) is Some {
                                let j = choose|j: int| 0 <= j < i + 1 && node_said(q, #[trigger] of@[j]) is Some;
                                assert(j == i || j < i);
                            }
                        }
                    }
                    i += 1;
                }
                let r = Sure {
                    always,
                    open,
                    of: each,
                };
                proof! {
                    assert(of@.take(of@.len() as int) =~= of@);
                    assert forall|q: Asked, w: World| #![trigger self.reads(q, w)] self.reads(q, w) implies r.is_a_clause(q) == (node_said(q, *node) is Some) by {
                        lemma_some_clause(q, *node, of@);
                    }
                }
                r
            }
        }
    }

    /// Whether what is asked of a field is a clause.
    #[verus_spec(r =>
        ensures
            match r {
                Firm::Always => forall|q: Asked, w: World| #[trigger] self.reads(q, w) ==> clause(q, named(name), *query) == Some(meaning::asks(q, named(name), *query)),
                Firm::Never => forall|q: Asked, w: World| #[trigger] self.reads(q, w) ==> clause(q, named(name), *query) is None,
                Firm::Unless(field) => self.knows(field) && field.or is Some && forall|q: Asked, w: World| #[trigger] self.reads(q, w) ==> clause(q, named(name), *query) == if second(q.env, (field.or->0).1.name()) {
                    None
                } else {
                    Some(meaning::has(q, field.name@, value_of(q, field.name@), field.kept, *query))
                },
            },
    )]
    fn firm(&self, name: Option<&Name>, query: &Query) -> Firm {
        let Some(name) = name else {
            return Firm::Always;
        };
        if same(&name.text, "*")
            || name.pattern
            || empty(&name.text)
            || matches!(self.dialect, Dialect::CarbonBlack)
            || same(&name.text, "_exists_")
        {
            return Firm::Always;
        }
        match query {
            Query::Text { text, quoted, near } => {
                let fuzzed = near.is_some() && !*quoted;
                let ranges = !*quoted && near.is_none() && one_sided(text).is_some();
                if fuzzed || ranges || !words::none(text) {
                    return Firm::Always;
                }
            }
            // Kibana has a prefix cut into words, and nothing is left of this one.
            Query::Like(bits) if matches!(self.dialect, Dialect::Elastic) => match prefix(bits) {
                Some(text) if words::none(text) => {}
                _ => return Firm::Always,
            },
            _ => return Firm::Always,
        }
        let field = self.field(&name.text);
        if matches!(field.kept, Kept::Words) {
            return Firm::Never;
        }
        if matches!(&field.or, Some((Kept::Words, _))) {
            return Firm::Unless(field);
        }
        Firm::Always
    }

    /// What is asked of a field, or of every one.
    #[verus_spec(r =>
        ensures
            self.right(r, |q: Asked| meaning::asks(q, named(name), *query)),
    )]
    fn asks(&self, name: Option<&Name>, query: &Query) -> Predicate {
        let name = match name {
            Some(name) if !same(&name.text, "*") => name,
            _ => return self.anywhere(query),
        };
        if name.pattern || empty(&name.text) {
            let of = Term::text(&name.text);
            let before = vec![of];
            proof_decl! {
                let ghost given = before@;
                let ghost values = |q: Asked| seq![Value::Str(name.text@)];
            }
            let r = self.asked_of_event("fields", before, query);
            proof! {
                assert(self.shows(given, values)) by {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies worth(w, of, at, Value::Str(name.text@)) by {
                        lemma_text_worth(w, of, at, name.text@);
                    }
                }
                assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::product_says(q, "fields"@, meaning::with_query(seq![kibana::event(q.row), Value::Str(name.text@)], *query))) by {
                    assert(seq![kibana::event(q.row)] + values(q) == seq![kibana::event(q.row), Value::Str(name.text@)]);
                }
            }
            return r;
        }
        if matches!(self.dialect, Dialect::CarbonBlack) {
            return self.process(&name.text, query);
        }
        if same(&name.text, "_exists_") {
            return self.exists(query);
        }
        let field = self.field(&name.text);
        let of = self.has(&field, &field.kept, query);
        let Some((other, why)) = &field.or else {
            return of;
        };
        if once(query) {
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, of, at, meaning::has(q, name.text@, value_of(q, name.text@), meaning::kept(q, name.text@), *query)) by {
                    assert(self.reads(q, w));
                    lemma_once(q, name.text@, value_of(q, name.text@), field.kept, *other, *query);
                }
            }
            return of;
        }
        let or = self.has(&field, other, query);
        let r = Predicate::open(why, of, or);
        proof! {
            self.lemma_open(r, *why, of, or, |q: Asked| meaning::has(q, field.name@, value_of(q, field.name@), field.kept, *query), |q: Asked| meaning::has(q, field.name@, value_of(q, field.name@), *other, *query));
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::has(q, name.text@, value_of(q, name.text@), meaning::kept(q, name.text@), *query)) by {
                assert(self.reads(q, w));
            }
        }
        r
    }

    /// A query without a field.
    #[verus_spec(r =>
        ensures
            self.right(r, |q: Asked| meaning::anything(*query) || meaning::product_says(q, "multi_match"@, meaning::with_query(seq![kibana::event(q.row)], *query))),
    )]
    fn anywhere(&self, query: &Query) -> Predicate {
        if anything(query) {
            let r = Predicate::literal(Truth::True);
            proof! { self.lemma_literal(r, true); }
            return r;
        }
        let before = Vec::new();
        proof_decl! {
            let ghost given = before@;
            let ghost values = |q: Asked| Seq::<Value>::empty();
        }
        let r = self.asked_of_event("multi_match", before, query);
        proof! {
            assert(self.shows(given, values));
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::product_says(q, "multi_match"@, meaning::with_query(seq![kibana::event(q.row)], *query))) by {
                assert(seq![kibana::event(q.row)] + values(q) == seq![kibana::event(q.row)]);
            }
        }
        r
    }

    /// `_exists_:f`.
    #[verus_spec(r =>
        requires
            !(self.dialect is CarbonBlack),
        ensures
            self.right(r, |q: Asked| meaning::exists_for(q, *query)),
    )]
    fn exists(&self, query: &Query) -> Predicate {
        match query {
            Query::Text {
                text, near: None, ..
            } if !empty(text) && !has_char(text, '*') => {
                let field = self.field(text);
                if !matches!(field.kept, Kept::Other | Kept::Rounded) {
                    let r = is_there(&field.of);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::exists_for(q, *query)) by {
                            assert(self.reads(q, w));
                            assert(worth(w, field.of, at, value_of(q, text@)));
                        }
                    }
                    return r;
                }
                if matches!(field.kept, Kept::Other) {
                    let name = Term::text(text);
                    let args = vec![name];
                    proof_decl! { let ghost given = args@; }
                    let r = boxed_of_event("_exists_", args);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::exists_for(q, *query)) by {
                            assert(self.reads(q, w));
                            lemma_text_worth(w, name, at, text@);
                            assert(each_worth(w, given, at, seq![Value::Str(text@)]));
                            assert(of_event(at.row, seq![Value::Str(text@)]) =~= seq![kibana::event(q.row), Value::Str(text@)]);
                        }
                    }
                    return r;
                }
                let of = field.of.again();
                proof_decl! { let ghost args = seq![of]; }
                let r = boxed("_exists_", vec![of]);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::exists_for(q, *query)) by {
                        assert(self.reads(q, w));
                        let v = value_of(q, text@);
                        assert(worth(w, of, at, v));
                        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, meaning::exists_for(q, *query)) by {
                            lemma_box_of(w, at, p, "_exists_"@, args, seq![v]);
                        }
                    }
                }
                return r;
            }
            _ => {}
        }
        let before = Vec::new();
        proof_decl! {
            let ghost given = before@;
            let ghost values = |q: Asked| Seq::<Value>::empty();
        }
        let r = self.asked_of_event("_exists_", before, query);
        proof! {
            assert(self.shows(given, values));
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::exists_for(q, *query)) by {
                assert(seq![kibana::event(q.row)] + values(q) == seq![kibana::event(q.row)]);
                assert(meaning::exists_for(q, *query) == meaning::product_says(q, "_exists_"@, meaning::with_query(seq![kibana::event(q.row)], *query)));
            }
        }
        r
    }

    /// The product is asked a query whole, of the event: what stands before it, its
    /// text and what kind of query it is.
    #[verus_spec(r =>
        ensures
            forall|values: spec_fn(Asked) -> Seq<Value>| #[trigger] self.shows(before@, values) ==> self.right(r, |q: Asked| meaning::product_says(q, what@, meaning::with_query(seq![kibana::event(q.row)] + values(q), *query))),
    )]
    fn asked_of_event(&self, what: &str, before: Vec<Term>, query: &Query) -> Predicate {
        let (text, kind) = (Term::text(&written(query)), Term::text(&manner(query)));
        proof_decl! { let ghost (given, shown, sort) = (before@, text, kind); }
        let mut args = before;
        args.push(text);
        args.push(kind);
        proof_decl! { let ghost all = args@; }
        let r = boxed_of_event(what, args);
        proof! {
            assert forall|values: spec_fn(Asked) -> Seq<Value>| #[trigger] self.shows(given, values) implies self.right(r, |q: Asked| meaning::product_says(q, what@, meaning::with_query(seq![kibana::event(q.row)] + values(q), *query))) by {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::product_says(q, what@, meaning::with_query(seq![kibana::event(q.row)] + values(q), *query))) by {
                    let v = meaning::with_query(values(q), *query);
                    lemma_text_worth(w, shown, at, meaning::written(*query));
                    lemma_text_worth(w, sort, at, meaning::manner(*query));
                    assert(each_worth(w, all, at, v)) by {
                        assert forall|i: int| 0 <= i < all.len() implies plainly((#[trigger] all[i]).formal()) && worth(w, all[i], at, v[i]) by {
                            if i < given.len() {
                                assert(all[i] == given[i]);
                            }
                        }
                    }
                    assert(of_event(at.row, v) =~= meaning::with_query(seq![kibana::event(q.row)] + values(q), *query));
                }
            }
        }
        r
    }

    /// The product is asked a query whole: what stands before it, its text and
    /// what kind of query it is.
    #[verus_spec(r =>
        ensures
            forall|values: spec_fn(Asked) -> Seq<Value>| #[trigger] self.shows(before@, values) ==> self.right(r, |q: Asked| meaning::product_says(q, what@, meaning::with_query(values(q), *query))),
    )]
    fn asked_whole(&self, what: &str, before: Vec<Term>, query: &Query) -> Predicate {
        let (text, kind) = (Term::text(&written(query)), Term::text(&manner(query)));
        proof_decl! { let ghost (given, shown, sort) = (before@, text, kind); }
        let mut args = before;
        args.push(text);
        args.push(kind);
        proof_decl! { let ghost all = args@; }
        let r = boxed(what, args);
        proof! {
            assert forall|values: spec_fn(Asked) -> Seq<Value>| #[trigger] self.shows(given, values) implies self.right(r, |q: Asked| meaning::product_says(q, what@, meaning::with_query(values(q), *query))) by {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::product_says(q, what@, meaning::with_query(values(q), *query))) by {
                    let v = meaning::with_query(values(q), *query);
                    lemma_text_worth(w, shown, at, meaning::written(*query));
                    lemma_text_worth(w, sort, at, meaning::manner(*query));
                    assert forall|i: int| 0 <= i < all.len() implies plainly((#[trigger] all[i]).formal()) && worth(w, all[i], at, v[i]) by {
                        if i < given.len() {
                            assert(all[i] == given[i]);
                        }
                    }
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, meaning::product_says(q, what@, v)) by {
                        lemma_box_of(w, at, p, what@, all, v);
                    }
                }
            }
        }
        r
    }

    /// The field of a name.
    #[verus_spec(r =>
        requires
            !(self.dialect is CarbonBlack),
        ensures
            r.name@ == name@,
            self.knows(r),
    )]
    fn field(&self, name: &str) -> Field {
        let graylog = matches!(self.dialect, Dialect::Graylog);
        let time = same(name, if graylog { "timestamp" } else { "@timestamp" });
        let column = if time {
            "$time".to_owned()
        } else {
            stored(name)
        };
        let of = Term::field(&column, None);
        let (kept, or) = if graylog {
            graylog_keeps(name)
        } else {
            self.elastic_keeps(name)
        };
        proof! { self.lemma_reaches(of, column@, name@); }
        Field {
            of,
            name: name.to_owned(),
            kept,
            or,
        }
    }

    /// How Elasticsearch keeps a field.
    #[verus_spec(r =>
        requires
            !(self.dialect is CarbonBlack) && !(self.dialect is Graylog),
        ensures
            forall|q: Asked, w: World| #[trigger] self.reads(q, w) ==> meaning::kept(q, name@) == either_kept(r, q),
            may_keep(r),
    )]
    fn elastic_keeps(&self, name: &str) -> (Kept, Option<(Kept, Unknown)>) {
        match mapped(name, self.ecs) {
            Mapped::Value(ty, false) => (Kept::Whole(ty), None),
            Mapped::Value(_, true) => {
                if is_wildcard(name) {
                    (Kept::Wildcard, None)
                } else {
                    (Kept::Constant, None)
                }
            }
            Mapped::Words => (Kept::Words, None),
            Mapped::Rounded => (Kept::Rounded, None),
            Mapped::Other => (Kept::Other, None),
            Mapped::Unknown => {
                let why = unknown(self.dialect, "mapping", name);
                (Kept::Whole(Ty::Unknown), Some((Kept::Words, why)))
            }
        }
    }

    /// Whether a field has a value that a query asks for, kept in one way.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::has(q, field.name@, value_of(q, field.name@), *how, *query)),
    )]
    fn has(&self, field: &Field, how: &Kept, query: &Query) -> Predicate {
        if matches!(how, Kept::Other) {
            let name = Term::text(&field.name);
            let before = vec![name];
            proof_decl! {
                let ghost given = before@;
                let ghost values = |q: Asked| seq![Value::Str(field.name@)];
            }
            let r = self.asked_of_event(":", before, query);
            proof! {
                assert(self.shows(given, values)) by {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies worth(w, name, at, Value::Str(field.name@)) by {
                        lemma_text_worth(w, name, at, field.name@);
                    }
                }
                assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::has(q, field.name@, value_of(q, field.name@), *how, *query)) by {
                    assert(seq![kibana::event(q.row)] + values(q) == seq![kibana::event(q.row), Value::Str(field.name@)]);
                }
            }
            return r;
        }
        match query {
            Query::Text { text, quoted, near } => self.text(field, how, text, *quoted, near),
            Query::Like(bits) => self.like(field, how, bits),
            Query::Regexp(body) => self.regexp(field, how, body),
            Query::Range(low, high) => self.range(field, how, low, high),
        }
    }

    /// What the product is asked whole.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::boxed(q, what@, value_of(q, field.name@), text@)),
    )]
    fn asked(&self, what: &str, field: &Field, text: &str) -> Predicate {
        let (own, shows) = (field.of.again(), Term::text(text));
        proof_decl! { let ghost args = seq![own, shows]; }
        let r = boxed(what, vec![own, shows]);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::boxed(q, what@, value_of(q, field.name@), text@)) by {
                let v = value_of(q, field.name@);
                assert(worth(w, field.of, at, v));
                assert(worth(w, own, at, v));
                lemma_text_worth(w, shows, at, text@);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, meaning::boxed(q, what@, v, text@)) by {
                    lemma_box_of(w, at, p, what@, args, seq![v, Value::Str(text@)]);
                }
            }
        }
        r
    }

    /// What finds nothing.
    #[verus_spec(r =>
        ensures
            self.right(r, |q: Asked| false),
    )]
    fn never(&self) -> Predicate {
        let r = Predicate::literal(Truth::False);
        proof! { self.lemma_literal(r, false); }
        r
    }

    /// Whether a field has a value.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| there(value_of(q, field.name@))),
    )]
    fn present(&self, field: &Field) -> Predicate {
        let r = is_there(&field.of);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, there(value_of(q, field.name@))) by {
                assert(worth(w, field.of, at, value_of(q, field.name@)));
            }
        }
        r
    }

    /// Whether a field has a text that is another in any letter case.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::folded(q, value_of(q, field.name@), text@)),
    )]
    fn folded(&self, field: &Field, text: &str) -> Predicate {
        let op = Op::Eq(Some(Choice::of(Case::Simple)));
        let (own, value) = (field.of.again(), Term::text(text));
        proof_decl! { let ghost given = seq![value]; }
        let r = test(own, op, vec![value]);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::folded(q, value_of(q, field.name@), text@)) by {
                let v = value_of(q, field.name@);
                assert(worth(w, field.of, at, v));
                assert(worth(w, own, at, v));
                lemma_text_worth(w, value, at, text@);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, meaning::folded(q, v, text@)) by {
                    Case::Simple.lemma_reads();
                    lemma_tests_tell(w, p, own, op, given, at, v, seq![Value::Str(text@)]);
                }
            }
        }
        r
    }

    /// Whether a field has a text like a pattern.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::is_like(value_of(q, field.name@), bits@, case)),
    )]
    fn is_like(&self, field: &Field, bits: &[Bit], case: Case) -> Predicate {
        let r = glob::like(&field.of, &marks(bits), case);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::is_like(value_of(q, field.name@), bits@, case)) by {
                assert(worth(w, field.of, at, value_of(q, field.name@)));
            }
        }
        r
    }

    /// Whether a field has a value that a text is read as.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            forall|of: Reads| #[trigger] read_as(read, of) ==> self.right(r, |q: Asked| meaning::is_read(q, value_of(q, field.name@), ty, of)),
    )]
    fn is_read(&self, field: &Field, ty: Ty, read: Read) -> Predicate {
        proof_decl! { let ghost asked = read; }
        let Some((is, readings)) = read else {
            return self.never();
        };
        proof_decl! { let ghost given = readings@; }
        let own = Val::new(field.of.again(), ty);
        let r = equal(&own, &is, readings);
        proof! {
            assert forall|of: Reads, q: Asked, w: World, at: Scope| #[trigger] read_as(asked, of) && #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::is_read(q, value_of(q, field.name@), ty, of)) by {
                assert(worth(w, field.of, at, value_of(q, field.name@)));
                assert(worth(w, own.term, at, value_of(q, field.name@)));
                assert(all_stand(given, (of->0).1));
            }
        }
        r
    }

    /// `field:text`.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::texted(q, field.name@, value_of(q, field.name@), *how, text@, quoted, *near)),
    )]
    #[expect(
        clippy::ref_option,
        reason = "what the tree holds, as the meaning has it"
    )]
    fn text(
        &self,
        field: &Field,
        how: &Kept,
        text: &str,
        quoted: bool,
        near: &Option<String>,
    ) -> Predicate {
        let sided = if quoted || near.is_some() {
            None
        } else {
            one_sided(text)
        };
        if let Some((order, end)) = sided {
            return self.sided(field, how, order, &end);
        }
        match near {
            Some(distance) if !quoted => self.fuzzy(field, how, text, distance),
            _ => self.equals(field, how, text, quoted, near),
        }
    }

    /// `field:text~distance`, not within quotes.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::fuzzy(q, value_of(q, field.name@), *how, text@, distance@)),
    )]
    fn fuzzy(&self, field: &Field, how: &Kept, text: &str, distance: &str) -> Predicate {
        match how {
            // A fuzzy query is one of texts.
            Kept::Stamp
            | Kept::Whole(Ty::Int | Ty::Long | Ty::Double | Ty::Bool | Ty::Ip | Ty::Time) => {
                return self.never();
            }
            Kept::Whole(Ty::Version) | Kept::Rounded => {
                return self.asked_near(field, text, distance);
            }
            _ => {}
        }
        if !same(distance, "0") {
            return self.asked_near(field, text, distance);
        }
        match how {
            // The text is lowered and not cut: it is one word, or it is none.
            Kept::Words => {
                if words::whole(text) {
                    let r = words::found(&field.of, text, false);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, kibana::worded(q.env, q.own, value_of(q, field.name@), text@, false)) by {
                            assert(worth(w, field.of, at, value_of(q, field.name@)));
                        }
                    }
                    r
                } else if words::followed(text) {
                    self.never()
                } else {
                    self.asked_near(field, text, distance)
                }
            }
            Kept::Folded => {
                if folds_some(text) {
                    return self.asked(":", field, text);
                }
                self.folded(field, text)
            }
            _ => {
                let bits = vec![Bit::Is(text.to_owned())];
                proof! { assert(meaning::shape(bits@) =~= seq![glob::Part::Is(text@)]); }
                self.is_like(field, &bits, Case::Exact)
            }
        }
    }

    /// The values within a distance of a text, which the product is asked.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::in_distance(q, value_of(q, field.name@), text@, distance@)),
    )]
    fn asked_near(&self, field: &Field, text: &str, distance: &str) -> Predicate {
        let r = self.asked_at("fuzzy", field, text, distance);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::in_distance(q, value_of(q, field.name@), text@, distance@)) by {
                assert(true_when(w, r, at, meaning::near_to(q, "fuzzy"@, value_of(q, field.name@), text@, distance@)));
            }
        }
        r
    }

    /// A phrase that the product is asked whole.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::phrased(q, value_of(q, field.name@), text@, *near)),
    )]
    #[expect(
        clippy::ref_option,
        reason = "what the tree holds, as the meaning has it"
    )]
    fn phrased(&self, field: &Field, text: &str, near: &Option<String>) -> Predicate {
        let distance = match near {
            Some(near) => near.as_str(),
            None => "0",
        };
        let r = self.asked_at("match_phrase", field, text, distance);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::phrased(q, value_of(q, field.name@), text@, *near)) by {
                assert(distance@ == meaning::distance_of(*near));
                assert(true_when(w, r, at, meaning::near_to(q, "match_phrase"@, value_of(q, field.name@), text@, distance@)));
            }
        }
        r
    }

    /// What the product is asked whole with a distance.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::near_to(q, what@, value_of(q, field.name@), text@, distance@)),
    )]
    fn asked_at(&self, what: &str, field: &Field, text: &str, distance: &str) -> Predicate {
        let (own, shows, far) = (field.of.again(), Term::text(text), Term::text(distance));
        proof_decl! { let ghost args = seq![own, shows, far]; }
        let r = boxed(what, vec![own, shows, far]);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::near_to(q, what@, value_of(q, field.name@), text@, distance@)) by {
                let values = seq![value_of(q, field.name@), Value::Str(text@), Value::Str(distance@)];
                assert(worth(w, field.of, at, values[0]));
                assert(worth(w, own, at, values[0]));
                lemma_text_worth(w, shows, at, text@);
                lemma_text_worth(w, far, at, distance@);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, meaning::product_says(q, what@, values)) by {
                    lemma_box_of(w, at, p, what@, args, values);
                }
            }
        }
        r
    }

    /// `field:>text`.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::sided(q, field.name@, value_of(q, field.name@), *how, order, end@)),
    )]
    fn sided(&self, field: &Field, how: &Kept, order: Order, end: &str) -> Predicate {
        let within = matches!(order, Order::Ge | Order::Le);
        let bound = Bound {
            text: if same(end, "*") {
                None
            } else {
                Some(end.to_owned())
            },
            within,
        };
        let none = Bound { text: None, within };
        if matches!(order, Order::Gt | Order::Ge) {
            self.range(field, how, &bound, &none)
        } else {
            self.range(field, how, &none, &bound)
        }
    }

    /// Whether a field has a value that a text is.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::equals(q, value_of(q, field.name@), *how, text@, quoted, *near)),
    )]
    #[expect(
        clippy::ref_option,
        reason = "what the tree holds, as the meaning has it"
    )]
    fn equals(
        &self,
        field: &Field,
        how: &Kept,
        text: &str,
        quoted: bool,
        near: &Option<String>,
    ) -> Predicate {
        match how {
            // The distance is one of words, and a value kept whole has none.
            Kept::Words => {
                if distant(near) && !words::plain(text) || quoted && !words::followed(text) {
                    return self.phrased(field, text, near);
                }
                let r = words::found(&field.of, text, quoted);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, kibana::worded(q.env, q.own, value_of(q, field.name@), text@, quoted)) by {
                        assert(worth(w, field.of, at, value_of(q, field.name@)));
                    }
                }
                r
            }
            Kept::Folded => {
                if folds_some(text) {
                    return self.asked(":", field, text);
                }
                self.folded(field, text)
            }
            Kept::Constant | Kept::Wildcard => {
                // Its `*` is a wildcard also between quotes.
                if matches!(how, Kept::Constant) && has_char(text, '*') {
                    return self.asked(":", field, text);
                }
                let read = reads(text, quoted, Ty::Text);
                self.is_read(field, Ty::Text, read)
            }
            Kept::Stamp => {
                let read = stamp(text);
                self.is_read(field, Ty::Time, read)
            }
            Kept::Whole(ty) => {
                if matches!(ty, Ty::Unknown) && odd_address(text) {
                    return self.asked(":", field, text);
                }
                let read = reads(text, quoted, *ty);
                self.is_read(field, *ty, read)
            }
            Kept::Rounded | Kept::Other => {
                if quoted {
                    return self.phrased(field, text, near);
                }
                self.asked(":", field, text)
            }
        }
    }

    /// `field:te*xt`.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::like(q, value_of(q, field.name@), *how, bits@)),
    )]
    fn like(&self, field: &Field, how: &Kept, bits: &[Bit]) -> Predicate {
        if lone(bits) && !matches!(how, Kept::Rounded) {
            return self.present(field);
        }
        let any = runs(bits);
        match how {
            Kept::Words => {
                if !any {
                    return self.like_words(field, bits);
                }
                self.a_word(field)
            }
            Kept::Wildcard => {
                if any {
                    self.present(field)
                } else if !has_text(bits) {
                    // The index finds an empty text by `?*`.
                    self.asked("wildcard", field, &pattern(bits))
                } else {
                    self.is_like(field, bits, Case::Exact)
                }
            }
            Kept::Constant => {
                if any {
                    self.present(field)
                } else if has_star(bits) {
                    // An escaped `*` is a wildcard there.
                    self.asked("wildcard", field, &pattern(bits))
                } else {
                    self.is_like(field, bits, Case::Exact)
                }
            }
            Kept::Folded => {
                if any {
                    self.present(field)
                } else if has_folds(bits) {
                    self.asked("wildcard", field, &pattern(bits))
                } else {
                    self.is_like(field, bits, Case::Simple)
                }
            }
            Kept::Whole(Ty::Text) if any => self.present(field),
            Kept::Whole(Ty::Text | Ty::Unknown) => self.is_like(field, bits, Case::Exact),
            Kept::Whole(Ty::Version) | Kept::Rounded | Kept::Other => {
                self.asked("wildcard", field, &pattern(bits))
            }
            // No other type has patterns.
            Kept::Whole(_) | Kept::Stamp => self.never(),
        }
    }

    /// Whether a field that is cut into words has one.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| kibana::a_word(q.env, q.own, value_of(q, field.name@))),
    )]
    fn a_word(&self, field: &Field) -> Predicate {
        let r = words::any(&field.of);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, kibana::a_word(q.env, q.own, value_of(q, field.name@))) by {
                assert(worth(w, field.of, at, value_of(q, field.name@)));
            }
        }
        r
    }

    /// The same of a pattern in a field that is cut into words.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::like_words(q, value_of(q, field.name@), bits@)),
    )]
    fn like_words(&self, field: &Field, bits: &[Bit]) -> Predicate {
        // Kibana has each part of a pattern cut into words first.
        let cut = matches!(self.dialect, Dialect::Elastic);
        match pieces(bits) {
            Some(all) if all.len() >= 2 && (!cut || all_plain(&all)) => {
                if let Some(r) = words::like(&field.of, &all) {
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::like_words(q, value_of(q, field.name@), bits@)) by {
                            assert(worth(w, field.of, at, value_of(q, field.name@)));
                        }
                    }
                    return r;
                }
            }
            _ => {}
        }
        self.asked("wildcard", field, &pattern(bits))
    }

    /// `field:/te.*xt/`.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::expressed(q, value_of(q, field.name@), *how, body@)),
    )]
    fn regexp(&self, field: &Field, how: &Kept, body: &str) -> Predicate {
        let Some(own) = grouped(body) else {
            return self.asked("regexp", field, body);
        };
        match how {
            Kept::Stamp => return self.never(),
            Kept::Whole(Ty::Version) | Kept::Words | Kept::Rounded | Kept::Other => {
                return self.asked("regexp", field, body);
            }
            Kept::Whole(ty) => {
                if !matches!(ty, Ty::Text | Ty::Unknown) {
                    return self.never();
                }
            }
            Kept::Wildcard => {
                if empty(&own) || has_char(&own, '~') {
                    return self.asked("regexp", field, body);
                }
            }
            Kept::Folded => {
                if folds_some(&own) {
                    return self.asked("regexp", field, body);
                }
            }
            Kept::Constant => {}
        }
        // The search engine under Graylog has the grammar of Elasticsearch 8.
        match taken(&own, matches!(self.dialect, Dialect::Graylog)) {
            // The search goes on without it.
            Taken::No => self.never(),
            Taken::Unsure => self.asked("regexp", field, body),
            Taken::Yes => {
                if matches!(how, Kept::Folded) {
                    // The index lowers the expression, `\D` too.
                    self.matches(field, Case::Simple, &lowered(&own))
                } else {
                    self.matches(field, Case::Exact, &own)
                }
            }
        }
    }

    /// Whether a field has a text that is an expression's.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::matches_whole(q, value_of(q, field.name@), case, body@)),
    )]
    fn matches(&self, field: &Field, case: Case, body: &str) -> Predicate {
        let op = Op::Regex(Choice::of(case), Grammar::Lucene, "s", Span::Whole);
        let (own, value) = (field.of.again(), Term::text(body));
        proof_decl! { let ghost given = seq![value]; }
        let r = test(own, op, vec![value]);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::matches_whole(q, value_of(q, field.name@), case, body@)) by {
                let v = value_of(q, field.name@);
                assert(worth(w, field.of, at, v));
                assert(worth(w, own, at, v));
                lemma_text_worth(w, value, at, body@);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, meaning::matches_whole(q, v, case, body@)) by {
                    lemma_regex_op(case, op, p->Test_0);
                    lemma_tests_tell(w, p, own, op, given, at, v, seq![Value::Str(body@)]);
                }
            }
        }
        r
    }

    /// `field:[low TO high]`.
    #[verus_spec(r =>
        requires
            self.knows(*field),
        ensures
            self.right(r, |q: Asked| meaning::in_range(q, field.name@, value_of(q, field.name@), *how, end_of(*low), end_of(*high))),
    )]
    fn range(&self, field: &Field, how: &Kept, low: &Bound, high: &Bound) -> Predicate {
        let every = low.text.is_none() && high.text.is_none();
        // A `wildcard` field leaves out a value that begins past U+00FF where no end
        // is above it, and such an end itself.
        if matches!(how, Kept::Wildcard)
            && (high.text.is_none() || !plain_end(low) || !plain_end(high))
        {
            return self.asked_range(field, low, high);
        }
        if every && matches!(how, Kept::Words) {
            return self.a_word(field);
        }
        if every && !matches!(how, Kept::Rounded) {
            return self.present(field);
        }
        let ty = match how {
            Kept::Wildcard | Kept::Constant => Ty::Text,
            Kept::Whole(ty) => *ty,
            Kept::Stamp => Ty::Time,
            Kept::Folded | Kept::Words | Kept::Rounded | Kept::Other => {
                return self.asked_range(field, low, high);
            }
        };
        // The index moves an end that is an empty text to the next one.
        if matches!(ty, Ty::Text | Ty::Unknown) && (empty_end(low) || empty_end(high)) {
            return self.asked_range(field, low, high);
        }
        if matches!(ty, Ty::Unknown) && (odd_end(low) || odd_end(high)) {
            return self.asked_range(field, low, high);
        }
        let from = ending(how, ty, from_low(low), low);
        let to = ending(how, ty, to_high(high), high);
        self.between(field, ty, from, to)
    }

    /// A range that the product is asked whole.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::product_says(q, "range"@, seq![value_of(q, field.name@), Value::Str(shown(end_of(*low).text)), Value::Str(shown(end_of(*high).text)), Value::Str(brackets(low.within, high.within))])),
    )]
    fn asked_range(&self, field: &Field, low: &Bound, high: &Bound) -> Predicate {
        let (own, from, to, ends) = (
            field.of.again(),
            Term::text(&said_end(low)),
            Term::text(&said_end(high)),
            Term::text(bracketed(low, high)),
        );
        proof_decl! { let ghost args = seq![own, from, to, ends]; }
        let r = boxed("range", vec![own, from, to, ends]);
        proof! {
            let (a, b) = (shown(end_of(*low).text), shown(end_of(*high).text));
            let c = brackets(low.within, high.within);
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::product_says(q, "range"@, seq![value_of(q, field.name@), Value::Str(a), Value::Str(b), Value::Str(c)])) by {
                let values = seq![value_of(q, field.name@), Value::Str(a), Value::Str(b), Value::Str(c)];
                assert(worth(w, field.of, at, values[0]));
                assert(worth(w, own, at, values[0]));
                lemma_text_worth(w, from, at, a);
                lemma_text_worth(w, to, at, b);
                lemma_text_worth(w, ends, at, c);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, meaning::product_says(q, "range"@, values)) by {
                    lemma_box_of(w, at, p, "range"@, args, values);
                }
            }
        }
        r
    }

    /// Whether a value of a field is between two ends.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            forall|from: Edge, to: Edge| #[trigger] ends_as(low, from) && #[trigger] ends_as(high, to) ==> self.right(r, |q: Asked| meaning::between(q, field.name@, value_of(q, field.name@), ty, from, to)),
    )]
    fn between(&self, field: &Field, ty: Ty, low: Ending, high: Ending) -> Predicate {
        let why = unknown(self.dialect, "version", &field.name);
        proof_decl! { let ghost ends = (low, high); }
        match (low, high) {
            (Some((above, a)), Some((below, b))) => {
                let (Some(a), Some(b)) = (a, b) else {
                    let r = self.never();
                    proof! {
                        assert forall|from: Edge, to: Edge, q: Asked, w: World, at: Scope| #[trigger] ends_as(ends.0, from) && #[trigger] ends_as(ends.1, to) && #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::between(q, field.name@, value_of(q, field.name@), ty, from, to)) by {
                            assert(!meaning::between(q, field.name@, value_of(q, field.name@), ty, from, to));
                        }
                    }
                    return r;
                };
                let value = Val::new(Term::element("v"), ty);
                let one = beside_end(&value, above, a, &why);
                let other = beside_end(&value, below, b, &why);
                let both = Predicate::all(vec![one, other]);
                let some = Predicate::some(field.of.again(), "v", both);
                let r = Predicate::settle(some);
                proof! {
                    assert forall|from: Edge, to: Edge, q: Asked, w: World, at: Scope| #[trigger] ends_as(ends.0, from) && #[trigger] ends_as(ends.1, to) && #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::between(q, field.name@, value_of(q, field.name@), ty, from, to)) by {
                        lemma_between(q, w, at, field.name@, ty, from, to, field.of, value, one, other, both, some, r);
                    }
                }
                r
            }
            (None, None) => self.present(field),
            (Some((order, end)), None) | (None, Some((order, end))) => {
                let Some(end) = end else {
                    return self.never();
                };
                let value = Val::new(field.of.again(), ty);
                let r = beside_end(&value, order, end, &why);
                proof! {
                    assert forall|from: Edge, to: Edge, q: Asked, w: World, at: Scope| #[trigger] ends_as(ends.0, from) && #[trigger] ends_as(ends.1, to) && #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::between(q, field.name@, value_of(q, field.name@), ty, from, to)) by {
                        assert(worth(w, field.of, at, value_of(q, field.name@)));
                        assert(worth(w, value.term, at, value_of(q, field.name@)));
                    }
                }
                r
            }
        }
    }
}

verus! {

/// What stands for a part, where it is no clause.
pub(crate) open spec fn or(of: Option<bool>, none: bool) -> bool {
    match of {
        Some(is) => is,
        None => none,
    }
}

/// Whether one of some parts, from one on, is a clause.
spec fn some_clause(q: Asked, of: Seq<Node<'_>>, from: int) -> bool {
    exists|k: int| from <= k < of.len() && node_said(q, #[trigger] of[k]) is Some
}

/// What a part of a connective says, or what stands for it.
spec fn part_said(q: Asked, of: Seq<Node<'_>>, all: bool, is: Holds, i: int) -> bool {
    or(
        node_said(q, of[i]),
        if i == 0 && !some_clause(q, of, 1) {
            is(q)
        } else {
            all
        },
    )
}

/// A connective is a clause where one of its parts is.
proof fn lemma_some_clause(q: Asked, node: Node<'_>, of: Seq<Node<'_>>)
    requires
        (node.is matches Is::All(all) && all@ == of) || (node.is matches Is::Any(any) && any@
            == of),
    ensures
        node_said(q, node) is Some <==> some_clause(q, of, 0),
{
    lemma_node(q, node);
    let says = saids(q, of);
    lemma_joined(node.is is All, says);
    if some_clause(q, of, 0) {
        let k = choose|k: int| 0 <= k < of.len() && node_said(q, #[trigger] of[k]) is Some;
        assert(says[k] is Some);
    } else {
        assert forall|i: int| 0 <= i < says.len() implies (#[trigger] says[i]) is None by {
            assert(says[i] == node_said(q, of[i]));
        }
    }
}

/// What the parts of a connective say together.
proof fn lemma_parts(q: Asked, node: Node<'_>, of: Seq<Node<'_>>, all: bool, is: Holds)
    requires
        of.len() > 0,
        if all {
            node.is matches Is::All(own) && own@ == of
        } else {
            node.is matches Is::Any(own) && own@ == of
        },
    ensures
        all ==> or(node_said(q, node), is(q)) == forall|i: int|
            0 <= i < of.len() ==> #[trigger] part_said(q, of, all, is, i),
        !all ==> or(node_said(q, node), is(q)) == exists|i: int|
            0 <= i < of.len() && #[trigger] part_said(q, of, all, is, i),
{
    lemma_node(q, node);
    let says = saids(q, of);
    lemma_joined(all, says);
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] says[i] == node_said(q, of[i]) by {}
    lemma_some_clause(q, node, of);
    let whole = node_said(q, node);
    assert(part_said(q, of, all, is, 0) == part_said(q, of, all, is, 0));
    if whole is Some {
        // The one that is a clause is the first, or one after it.
        let k = choose|k: int| 0 <= k < of.len() && node_said(q, #[trigger] of[k]) is Some;
        assert(k == 0 || some_clause(q, of, 1)) by {
            if k > 0 {
                assert(node_said(q, of[k]) is Some);
            }
        }
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] part_said(q, of, all, is, i)
            == or(says[i], all) by {}
        if all {
            if whole == Some(false) {
                let i = choose|i: int| 0 <= i < says.len() && #[trigger] says[i] == Some(false);
                assert(!part_said(q, of, all, is, i));
            } else {
                assert forall|i: int| 0 <= i < of.len() implies #[trigger] part_said(
                    q,
                    of,
                    all,
                    is,
                    i,
                ) by {
                    assert(says[i] != Some(false));
                }
            }
        } else {
            if whole == Some(true) {
                let i = choose|i: int| 0 <= i < says.len() && #[trigger] says[i] == Some(true);
                assert(part_said(q, of, all, is, i));
            } else {
                assert forall|i: int| 0 <= i < of.len() implies !(#[trigger] part_said(
                    q,
                    of,
                    all,
                    is,
                    i,
                )) by {
                    assert(says[i] != Some(true));
                }
            }
        }
    } else {
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] part_said(q, of, all, is, i)
            == if i == 0 {
            is(q)
        } else {
            all
        } by {
            assert(says[i] is None);
        }
        assert(part_said(q, of, all, is, 0) == is(q));
    }
}

/// How a field is kept, of a way and another that is open.
spec fn either_kept(of: (Kept, Option<(Kept, Unknown)>), q: Asked) -> Kept {
    match of.1 {
        Some((other, why)) if second(q.env, why.name()) => other,
        _ => of.0,
    }
}

/// The ways that may be open: whole, or in words or in lower case.
spec fn may_keep(of: (Kept, Option<(Kept, Unknown)>)) -> bool {
    of.1 matches Some((other, _)) ==> of.0 == Kept::Whole(Ty::Unknown) && (other is Words
        || other is Folded)
}

/// Whether a query asks the same of a field whether it is kept whole or not.
spec fn is_once(query: Query) -> bool {
    match query {
        Query::Text { quoted, near, .. } => meaning::far(near) && !quoted,
        Query::Like(bits) => meaning::lone(bits@),
        Query::Regexp(body) => meaning::grouped(body@) is None,
        Query::Range(..) => false,
    }
}

/// Such a query finds the same.
proof fn lemma_once(q: Asked, name: Seq<char>, v: Value, a: Kept, b: Kept, query: Query)
    requires
        is_once(query),
        a == Kept::Whole(Ty::Unknown),
        b is Words || b is Folded,
    ensures
        meaning::has(q, name, v, a, query) == meaning::has(q, name, v, b, query),
{
}

/// One value of the field is between two ends.
proof fn lemma_between(
    q: Asked,
    w: World,
    at: Scope,
    name: Seq<char>,
    ty: Ty,
    from: Edge,
    to: Edge,
    of: Term,
    value: Val,
    one: Predicate,
    other: Predicate,
    both: Predicate,
    some: Predicate,
    r: Predicate,
)
    requires
        from matches Some((_, Some(_))),
        to matches Some((_, Some(_))),
        q.env == w.env,
        q.now == w.run.now,
        worth(w, of, at, value_of(q, name)),
        forall|x: means::Term| #[trigger]
            says_term(value.term.formal(), x) ==> x == means::Term::Element("v"@),
        forall|here: Scope, x: Value| #[trigger]
            worth(w, value.term, here, x) ==> true_when(
                w,
                one,
                here,
                meaning::stands_to(q, name, ty, from, x),
            ) && true_when(w, other, here, meaning::stands_to(q, name, ty, to, x)),
        forall|p: means::Predicate| #[trigger]
            says(both.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![one, other],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(some.formal(), p) ==> (p matches means::Predicate::Some(x, n, each) && says_term(
                of.formal(),
                x,
            ) && n == "v"@ && says(both.formal(), *each)),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(s) && says(
                some.formal(),
                *s,
            )),
    ensures
        true_when(w, r, at, meaning::between(q, name, value_of(q, name), ty, from, to)),
{
    let v = value_of(q, name);
    let is = |x: Value|
        meaning::stands_to(q, name, ty, from, x) && meaning::stands_to(q, name, ty, to, x);
    let holds = crate::indexed::some_value(v, is);
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        let s = *p->Settle_0;
        let (x, each) = (s->Some_0, *s->Some_2);
        assert forall|i: int, here: Scope|
            0 <= i < listed(v).len() && alike(here, at) implies tells(
            w,
            each,
            #[trigger] here.element(i as nat, "v"@, listed(v)[i]),
            is(listed(v)[i]),
        ) by {
            let (there, y) = (here.element(i as nat, "v"@, listed(v)[i]), listed(v)[i]);
            assert forall|x: means::Term| #[trigger]
                says_term(value.term.formal(), x) implies gives(w, x, there, y) by {
                lemma_plain_gives(w, x, there, y);
            }
            assert(worth(w, value.term, there, y));
            let (ps, all) = (each->All_0, seq![one, other]);
            let hold = seq![
                meaning::stands_to(q, name, ty, from, y),
                meaning::stands_to(q, name, ty, to, y),
            ];
            assert(says(all[0].formal(), ps[0]) && says(all[1].formal(), ps[1]));
            lemma_all_tells(w, ps, there, hold);
            assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == is(y)) by {
                assert(hold[0] && hold[1] <==> is(y));
            }
        }
        lemma_some_tells(w, x, "v"@, each, at, v, is);
        lemma_settle_tells(w, s, at, holds);
    }
    assert(meaning::between(q, name, v, ty, from, to) == holds) by {
        let own = |one: Value|
            meaning::stands_to(q, name, ty, from, one) && meaning::stands_to(q, name, ty, to, one);
        assert forall|x: Value| #[trigger] own(x) == is(x) by {}
    }
}

impl Lower<'_, '_> {
    /// A truth value.
    proof fn lemma_literal(self, of: Predicate, is: bool)
        requires
            forall|p: means::Predicate| #[trigger]
                says(of.formal(), p) ==> (p matches means::Predicate::Lit(t) && (t is True
                    <==> is)),
        ensures
            self.right(of, |q: Asked| is),
    {
        assert forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) implies true_when(w, of, at, is) by {
            assert forall|p: means::Predicate| #[trigger] says(of.formal(), p) implies tells(
                w,
                p,
                at,
                is,
            ) by {
                lemma_literal_tells(w, p->Lit_0, at);
            }
        }
    }

    /// Not a predicate.
    proof fn lemma_not(self, r: Predicate, of: Predicate, is: Holds)
        requires
            self.right(of, is),
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::Not(s)
                    && *s matches means::Predicate::Settle(own) && says(of.formal(), *own)),
        ensures
            self.right(r, |q: Asked| !(is(q))),
    {
        assert forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) implies true_when(w, r, at, !(is(q))) by {
            assert(true_when(w, of, at, is(q)));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                !(is(q)),
            ) by {
                lemma_not_tells(w, *(*p->Not_0)->Settle_0, at, is(q));
            }
        }
    }

    /// One of two, as the environment decides.
    proof fn lemma_open(
        self,
        r: Predicate,
        why: Unknown,
        a: Predicate,
        b: Predicate,
        one: Holds,
        other: Holds,
    )
        requires
            self.right(a, one),
            self.right(b, other),
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                    of,
                    why,
                    a.formal(),
                    b.formal(),
                )),
        ensures
            self.right(
                r,
                |q: Asked|
                    if second(q.env, why.name()) {
                        other(q)
                    } else {
                        one(q)
                    },
            ),
    {
        assert forall|q: Asked, w: World, at: Scope| #[trigger]
            self.fits(q, w, at) implies true_when(
            w,
            r,
            at,
            if second(q.env, why.name()) {
                other(q)
            } else {
                one(q)
            },
        ) by {
            assert(true_when(w, a, at, one(q)) && true_when(w, b, at, other(q)));
            lemma_either(w, r, at, why, a, b, one(q), other(q));
        }
    }

    /// A column is the value of its field.
    proof fn lemma_reaches(self, of: Term, column: Seq<char>, name: Seq<char>)
        requires
            column == meaning::column_of(self.dialect, name),
            plainly(of.formal()),
            forall|x: means::Term| #[trigger]
                says_term(of.formal(), x) ==> x == means::Term::Field(column, None),
        ensures
            self.reaches(of, name),
    {
        assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies worth(
            w,
            of,
            at,
            value_of(q, name),
        ) by {
            assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
                w,
                x,
                at,
                value_of(q, name),
            ) by {
                lemma_plain_gives(w, x, at, value_of(q, name));
            }
        }
    }
}

} // verus!

/// `true` or `false`.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Lit(t) && (t is True <==> is)),
)]
fn literal_of(is: bool) -> Predicate {
    Predicate::literal(if is { Truth::True } else { Truth::False })
}

/// Why a value is open: a choice for each field.
#[verus_spec(r =>
    ensures
        r.name() == undecided(name@, field@),
)]
fn unknown(dialect: Dialect, name: &str, field: &str) -> Unknown {
    let mut id = "lucene:".to_owned();
    id.push_str(name);
    id.push(':');
    id.push_str(field);
    proof! {
        reveal_strlit(":");
        assert(id@ =~= undecided(name@, field@));
    }
    Unknown::new(&id, &because(dialect, name))
}

/// What the profile says of it.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(dialect: Dialect, name: &str) -> String {
    profile(dialect).unknown(name).reason
}

/// How Graylog keeps a field.
#[verus_spec(r =>
    ensures
        forall|q: Asked| q.dialect is Graylog ==> #[trigger] meaning::kept(q, name@) == either_kept(r, q),
        may_keep(r),
)]
fn graylog_keeps(name: &str) -> (Kept, Option<(Kept, Unknown)>) {
    if same(name, "timestamp") {
        return (Kept::Stamp, None);
    }
    if same(name, "message") || same(name, "full_message") {
        return (Kept::Words, None);
    }
    if same(name, "source") {
        return (Kept::Folded, None);
    }
    // Of the index, or of the server that took the message.
    if same(name, "streams") || begins(name, "_") || begins(name, "gl2_") {
        return (Kept::Other, None);
    }
    let other = match schemed(name) {
        Schemed::Cut => Kept::Words,
        Schemed::Lowered => Kept::Folded,
        Schemed::Plain => return (Kept::Whole(Ty::Unknown), None),
    };
    let why = unknown(Dialect::Graylog, "schema", name);
    (Kept::Whole(Ty::Unknown), Some((other, why)))
}

/// What Graylog's schema says of a field.
// unproved(vendor): the schema is Graylog's data
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::schemed(name@),
)]
fn schemed(name: &str) -> Schemed {
    match opentide_lucene::graylog_schema::field(name) {
        Some(field) if field.is_analyzed() => Schemed::Cut,
        Some(field) if field.is_lowercase() => Schemed::Lowered,
        _ => Schemed::Plain,
    }
}

/// Whether ECS has a field as a `wildcard` one.
// unproved(vendor): what ECS maps a name to is Elastic's data
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::of_wildcards(name@),
)]
pub(crate) fn is_wildcard(name: &str) -> bool {
    opentide_ecs::field(name).is_some_and(|field| field.type_name == "wildcard")
}

/// Whether a text begins with another.
// unproved(library): Verus has no specification of `str::starts_with` for a text
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::begins(text@, with@),
)]
fn begins(text: &str, with: &str) -> bool {
    text.starts_with(with)
}

/// Whether a text has no character.
#[verus_spec(r =>
    ensures
        r == (text@.len() == 0),
)]
pub(crate) fn empty(text: &str) -> bool {
    text.chars().next().is_none()
}

/// Whether a text has no word, or may have none.
#[verus_spec(r =>
    ensures
        r == (meaning::wordless(text@) || kibana::unsure(text@)),
)]
fn has_no_word(text: &str) -> bool {
    words::none(text) || words::doubtful(text)
}

/// Whether a distance is more than none.
#[verus_spec(r =>
    ensures
        r == meaning::far(*near),
)]
#[expect(
    clippy::ref_option,
    reason = "what the tree holds, as the meaning has it"
)]
fn distant(near: &Option<String>) -> bool {
    match near {
        Some(near) => !same(near, "0"),
        None => false,
    }
}

/// `>=5`: the operator, and what follows it. `>=` alone is all after `=`, and a
/// sign alone is a text.
#[verus_spec(r =>
    ensures
        match r {
            Some((order, end)) => meaning::one_sided(text@) == Some((order, end@)),
            None => meaning::one_sided(text@) is None,
        },
)]
fn one_sided(text: &str) -> Option<(Order, String)> {
    let (mut first, mut second) = (None, None);
    let (mut after, mut later) = (String::new(), String::new());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            first == (if iter.index() > 0 { Some(text@[0]) } else { None }),
            second == (if iter.index() > 1 { Some(text@[1]) } else { None }),
            iter.index() > 0 ==> after@ =~= text@.subrange(1, iter.index() as int),
            iter.index() > 1 ==> later@ =~= text@.subrange(2, iter.index() as int),
            iter.index() == 0 ==> after@.len() == 0,
            iter.index() <= 1 ==> later@.len() == 0,
    ))]
    for c in text.chars() {
        if first.is_none() {
            first = Some(c);
        } else {
            after.push(c);
            if second.is_none() {
                second = Some(c);
            } else {
                later.push(c);
            }
        }
    }
    proof! {
        assert(text@.len() > 0 ==> after@ =~= text@.skip(1));
        assert(text@.len() > 1 ==> later@ =~= text@.skip(2));
    }
    let (alone, more) = (empty(&after), !empty(&later));
    match (first, second) {
        (Some('>'), Some('=')) if more => Some((Order::Ge, later)),
        (Some('<'), Some('=')) if more => Some((Order::Le, later)),
        (Some('>'), _) if !alone => Some((Order::Gt, after)),
        (Some('<'), _) if !alone => Some((Order::Lt, after)),
        _ => None,
    }
}

/// Whether a query asks the same of a field, whether it is kept whole or not.
#[verus_spec(r =>
    ensures
        r == is_once(*query),
)]
fn once(query: &Query) -> bool {
    match query {
        Query::Text { quoted, near, .. } => distant(near) && !*quoted,
        Query::Like(bits) => lone(bits),
        Query::Regexp(body) => grouped(body).is_none(),
        Query::Range(..) => false,
    }
}

/// Whether a query is `*` alone.
#[verus_spec(r =>
    ensures
        r == meaning::anything(*query),
)]
fn anything(query: &Query) -> bool {
    match query {
        Query::Like(bits) => lone(bits),
        _ => false,
    }
}

/// Whether a pattern is one `*`.
#[verus_spec(r =>
    ensures
        r == meaning::lone(bits@),
)]
fn lone(bits: &[Bit]) -> bool {
    bits.len() == 1 && matches!(bits[0], Bit::Run)
}

/// The text of a prefix.
#[verus_spec(r =>
    ensures
        match r {
            Some(text) => meaning::prefix(bits@) == Some(text@),
            None => meaning::prefix(bits@) is None,
        },
)]
fn prefix(bits: &[Bit]) -> Option<&str> {
    if bits.len() != 2 || !matches!(bits[1], Bit::Run) {
        return None;
    }
    match &bits[0] {
        Bit::Is(text) => Some(text.as_str()),
        _ => None,
    }
}

/// Whether a pattern is wildcards for any run alone.
#[verus_spec(r =>
    ensures
        r == meaning::runs(bits@),
)]
fn runs(bits: &[Bit]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bits.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] bits@[k]) is Run,
        decreases bits.len() - i
    ))]
    while i < bits.len() {
        if !matches!(bits[i], Bit::Run) {
            proof! { assert(!(bits@[i as int] is Run)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a pattern has a text.
#[verus_spec(r =>
    ensures
        r == meaning::some_text(bits@, |text: Seq<char>| true),
)]
fn has_text(bits: &[Bit]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bits.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] bits@[k]) is Is),
        decreases bits.len() - i
    ))]
    while i < bits.len() {
        if let Bit::Is(_) = &bits[i] {
            proof! { assert(bits@[i as int] is Is); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a text of a pattern has a `*`.
#[verus_spec(r =>
    ensures
        r == meaning::some_text(bits@, |text: Seq<char>| text.contains('*')),
)]
fn has_star(bits: &[Bit]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bits.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] bits@[k]) matches Bit::Is(text) && text@.contains('*')),
        decreases bits.len() - i
    ))]
    while i < bits.len() {
        match &bits[i] {
            Bit::Is(text) if has_char(text, '*') => {
                proof! { assert(bits@[i as int] matches Bit::Is(text) && text@.contains('*')); }
                return true;
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// Whether a text of a pattern has a letter with two lower-case forms.
#[verus_spec(r =>
    ensures
        r == meaning::some_text(bits@, |text: Seq<char>| meaning::folds_some(text)),
)]
fn has_folds(bits: &[Bit]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bits.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] bits@[k]) matches Bit::Is(text) && meaning::folds_some(text@)),
        decreases bits.len() - i
    ))]
    while i < bits.len() {
        match &bits[i] {
            Bit::Is(text) if folds_some(text) => {
                proof! { assert(bits@[i as int] matches Bit::Is(text) && meaning::folds_some(text@)); }
                return true;
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// Whether a text has a letter with two lower-case forms.
#[verus_spec(r =>
    ensures
        r == meaning::folds_some(text@),
)]
fn folds_some(text: &str) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            forall|k: int| 0 <= k < iter.index() ==> !kibana::folds_apart(#[trigger] text@[k]),
    ))]
    for c in text.chars() {
        if words::folds_apart(c) {
            proof! { assert(kibana::folds_apart(text@[iter.index() as int])); }
            return true;
        }
    }
    false
}

/// Whether each of some texts is one word, or nothing, by itself.
#[verus_spec(r =>
    ensures
        r == !exists|i: int| 0 <= i < views(of@).len() && !meaning::word_or_none(#[trigger] views(of@)[i]),
)]
fn all_plain(of: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> meaning::word_or_none(#[trigger] views(of@)[k]),
        decreases of.len() - i
    ))]
    while i < of.len() {
        if !words::plain(&of[i]) {
            proof! { assert(!meaning::word_or_none(views(of@)[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// The parts of a pattern whose wildcards are `*` and `?`.
#[verus_spec(r =>
    ensures
        glob::parts(r@) == meaning::shape(bits@),
)]
fn marks(bits: &[Bit]) -> Vec<Mark> {
    let mut out: Vec<Mark> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bits.len(),
            out.len() == i,
            forall|k: int| 0 <= k < i ==> glob::part(#[trigger] out@[k]) == meaning::of_bit(bits@[k]),
        decreases bits.len() - i
    ))]
    while i < bits.len() {
        out.push(match &bits[i] {
            Bit::Is(text) => Mark::Is(text.as_str().to_owned()),
            Bit::Run => Mark::Run,
            Bit::One => Mark::One,
        });
        i += 1;
    }
    proof! { assert(glob::parts(out@) =~= meaning::shape(bits@)); }
    out
}

/// The same as a text.
#[verus_spec(r =>
    ensures
        r@ == meaning::pattern_of(bits@),
)]
fn pattern(bits: &[Bit]) -> String {
    glob::written(&marks(bits))
}

/// The texts between the `*` of a pattern. `None` where it has a `?`.
#[verus_spec(r =>
    ensures
        match r {
            Some(all) => meaning::between_runs(bits@) == Some(views(all@)),
            None => meaning::between_runs(bits@) is None,
        },
)]
fn pieces(bits: &[Bit]) -> Option<Vec<String>> {
    let (mut done, mut last): (Vec<String>, String) = (Vec::new(), String::new());
    let mut i = 0;
    proof! {
        assert(last@ =~= Seq::<char>::empty());
        assert(views(done@).push(last@) =~= seq![Seq::<char>::empty()]);
        assert(bits@.take(0).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bits.len(),
            meaning::between_runs(bits@.take(i as int)) == Some(views(done@).push(last@)),
        decreases bits.len() - i
    ))]
    while i < bits.len() {
        proof_decl! { let ghost (was, rest) = (views(done@), last@); }
        proof! {
            let now = bits@.take(i + 1);
            assert(now.drop_last() =~= bits@.take(i as int));
            assert(now.last() == bits@[i as int]);
            assert(was.push(rest).drop_last() =~= was);
        }
        match &bits[i] {
            Bit::Is(text) => last.push_str(text),
            Bit::Run => {
                done.push(last);
                last = String::new();
                proof! {
                    assert(last@ =~= Seq::<char>::empty());
                    assert(views(done@) =~= was.push(rest));
                }
            }
            Bit::One => {
                proof! { lemma_no_runs(bits@, i + 1); }
                return None;
            }
        }
        i += 1;
    }
    proof! { assert(bits@.take(bits@.len() as int) =~= bits@); }
    proof_decl! { let ghost all = views(done@).push(last@); }
    done.push(last);
    proof! { assert(views(done@) =~= all); }
    Some(done)
}

verus! {

/// A pattern with a `?` has no texts between its `*` alone.
proof fn lemma_no_runs(bits: Seq<Bit>, n: int)
    requires
        0 <= n <= bits.len(),
        meaning::between_runs(bits.take(n)) is None,
    ensures
        meaning::between_runs(bits) is None,
    decreases bits.len() - n,
{
    if n < bits.len() {
        assert(bits.take(n + 1).drop_last() =~= bits.take(n));
        lemma_no_runs(bits, n + 1);
    } else {
        assert(bits.take(n) =~= bits);
    }
}

} // verus!

/// An end of a range as a box shows it.
#[verus_spec(r =>
    ensures
        r@ == shown(end_of(*bound).text),
)]
fn said_end(bound: &Bound) -> String {
    match &bound.text {
        Some(text) => text.as_str().to_owned(),
        None => "*".to_owned(),
    }
}

/// A query as a box shows it.
#[verus_spec(r =>
    ensures
        r@ == meaning::written(*query),
)]
fn written(query: &Query) -> String {
    match query {
        Query::Text { text, .. } => text.as_str().to_owned(),
        Query::Like(bits) => pattern(bits),
        Query::Regexp(body) => {
            let mut out = "/".to_owned();
            out.push_str(body);
            out.push('/');
            proof! {
                reveal_strlit("/");
                assert(out@ =~= "/"@ + body@ + "/"@);
            }
            out
        }
        Query::Range(low, high) => {
            let mut out = unspaced(&said_end(low));
            out.push_str(" TO ");
            out.push_str(&unspaced(&said_end(high)));
            out
        }
    }
}

/// A text with a `\` before each space and each `\`.
#[verus_spec(r =>
    ensures
        r@ == meaning::unspaced(text@),
)]
fn unspaced(text: &str) -> String {
    let mut out = String::new();
    proof! { assert(out@ =~= meaning::unspaced(text@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@ == meaning::unspaced(text@.take(iter.index() as int)),
    ))]
    for c in text.chars() {
        proof_decl! { let ghost n = iter.index() as int; }
        proof! { assert(text@.take(n + 1).drop_last() =~= text@.take(n)); }
        if c == ' ' || c == '\\' {
            out.push('\\');
        }
        out.push(c);
        proof! { assert(out@ =~= meaning::unspaced(text@.take(n + 1))); }
    }
    proof! { assert(text@.take(text@.len() as int) =~= text@); }
    out
}

/// The brackets of a range.
#[verus_spec(r =>
    ensures
        r@ == brackets(low.within, high.within),
)]
fn bracketed(low: &Bound, high: &Bound) -> &'static str {
    match (low.within, high.within) {
        (true, true) => "[]",
        (true, false) => "[}",
        (false, true) => "{]",
        (false, false) => "{}",
    }
}

/// What kind of query it is, with the distance that follows it.
#[verus_spec(r =>
    ensures
        r@ == meaning::manner(*query),
)]
fn manner(query: &Query) -> String {
    match query {
        Query::Text { quoted, near, .. } => {
            let mut out = if *quoted { "phrase" } else { "term" }.to_owned();
            if let Some(distance) = near {
                proof_decl! { let ghost kind = out@; }
                out.push('~');
                out.push_str(distance);
                proof! {
                    reveal_strlit("~");
                    assert(out@ =~= kind + "~"@ + distance@);
                }
            }
            out
        }
        Query::Like(_) => "wildcard".to_owned(),
        Query::Regexp(_) => "regexp".to_owned(),
        Query::Range(low, high) => bracketed(low, high).to_owned(),
    }
}

/// Adds all that a part of a query says, word by word.
#[verus_spec(
    ensures
        views(final(out)@) == views(old(out)@) + words_in(*part),
    decreases *part,
)]
fn say(part: &Part, out: &mut Vec<String>) {
    proof_decl! { let ghost start = views(out@); }
    match &part.says {
        Says::Asks(name, query) => {
            match name {
                Some(name) => {
                    add(
                        out,
                        if name.pattern { "fields" } else { "field" }.to_owned(),
                    );
                    add(out, name.text.as_str().to_owned());
                }
                None => add(out, "alone".to_owned()),
            }
            add(out, written(query));
            add(out, manner(query));
            proof! { assert(views(out@) =~= start + words_in(*part)); }
        }
        Says::List { of, mixed } => {
            add(out, if *mixed { "mixed(" } else { "(" }.to_owned());
            proof_decl! { let ghost open = if *mixed { "mixed("@ } else { "("@ }; }
            let mut i = 0;
            proof! { assert(views(out@) =~= start + seq![open] + words_of_clauses(*of, 0)); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of.len(),
                    part.says matches Says::List { of: all, .. } && all == *of,
                    views(out@) == start + seq![open] + words_of_clauses(*of, i as nat),
                decreases of.len() - i
            ))]
            while i < of.len() {
                let clause = &of[i];
                add(out, role_word(clause.role).to_owned());
                say(&clause.part, out);
                i += 1;
                proof! { assert(views(out@) =~= start + seq![open] + words_of_clauses(*of, i as nat)); }
            }
            add(out, ")".to_owned());
            proof! { assert(views(out@) =~= start + words_in(*part)); }
        }
    }
}

/// One word more.
#[verus_spec(
    ensures
        views(final(out)@) == views(old(out)@).push(word@),
)]
fn add(out: &mut Vec<String>, word: String) {
    out.push(word);
    proof! { assert(views(out@) =~= views(old(out)@).push(word@)); }
}

/// What a clause is to its list, in a word.
#[verus_spec(r =>
    ensures
        r@ == meaning::role_word(role),
)]
fn role_word(role: Role) -> &'static str {
    match role {
        Role::Must => "must",
        Role::Should => "should",
        Role::Not => "not",
    }
}

/// What shows a list to the product: its words as one constant.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, list_shown(*part)),
)]
fn shown_list(part: &Part) -> Term {
    let mut said = Vec::new();
    say(part, &mut said);
    let mut all: Vec<Json> = Vec::with_capacity(said.len());
    let mut i = 0;
    proof! { assert(views(said@) =~= words_in(*part)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= said.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> json(#[trigger] all@[k]) == formal::Json::Str(said@[k]@),
        decreases said.len() - i
    ))]
    while i < said.len() {
        all.push(form::text(&said[i]));
        i += 1;
    }
    proof_decl! { let ghost items = all@; }
    let of = Constant::Json(form::list(all));
    proof_decl! { let ghost says_of = of.says(); }
    let r = Term::constant(of);
    proof! {
        let value = list_shown(*part);
        let words = words_in(*part);
        let written = says_of.0->List_0;
        assert(written.len() == words.len());
        assert forall|k: int| 0 <= k < words.len() implies #[trigger] written[k] == formal::Json::Str(words[k]) by {
            assert(written[k] == json(items[k]));
            assert(views(said@)[k] == said@[k]@);
        }
        let read = formal::value_of(says_of.0)->List_0;
        let values = words.map_values(|word: Seq<char>| Value::Str(word));
        assert(read =~= values) by {
            assert forall|k: int| 0 <= k < words.len() implies #[trigger] read[k] == values[k] by {
                reveal_with_fuel(formal::value_of, 2);
                assert(written[k] == formal::Json::Str(words[k]));
            }
        }
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, value) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, value) by {
                lemma_plain_gives(w, x, at, value);
            }
        }
    }
    r
}

/// Whether an end is none, or of ASCII.
#[verus_spec(r =>
    ensures
        r == meaning::plain_end(end_of(*bound)),
)]
fn plain_end(bound: &Bound) -> bool {
    match &bound.text {
        Some(text) => ascii(text),
        None => true,
    }
}

/// Whether an end is a network that the index refuses.
#[verus_spec(r =>
    ensures
        r == meaning::odd_end(end_of(*bound)),
)]
fn odd_end(bound: &Bound) -> bool {
    match &bound.text {
        Some(text) => odd_address(text),
        None => false,
    }
}

/// Whether an end is an empty text.
#[verus_spec(r =>
    ensures
        r == (end_of(*bound).text == Some(Seq::<char>::empty())),
)]
fn empty_end(bound: &Bound) -> bool {
    match &bound.text {
        Some(text) => {
            proof! { assert(text@.len() == 0 ==> text@ =~= Seq::empty()); }
            empty(text)
        }
        None => false,
    }
}

/// How a value stands to the lower end of a range.
#[verus_spec(r =>
    ensures
        r == meaning::from_low(end_of(*bound)),
)]
const fn from_low(bound: &Bound) -> Order {
    if bound.within { Order::Ge } else { Order::Gt }
}

/// How a value stands to its upper end.
#[verus_spec(r =>
    ensures
        r == meaning::to_high(end_of(*bound)),
)]
const fn to_high(bound: &Bound) -> Order {
    if bound.within { Order::Le } else { Order::Lt }
}

/// An end of a range, read as the field is kept.
#[verus_spec(r =>
    ensures
        ends_as(r, meaning::ended(*how, ty, order, end_of(*bound))),
)]
fn ending(how: &Kept, ty: Ty, order: Order, bound: &Bound) -> Ending {
    let Some(text) = &bound.text else {
        return None;
    };
    let read = if matches!(how, Kept::Stamp) {
        stamp(text)
    } else if matches!(ty, Ty::Unknown) && one_part(text) {
        versioned(text)
    } else {
        reads(text, false, ty)
    };
    Some((order, read))
}

/// A bound of one part beside a field of unknown mapping, which may be a version.
#[verus_spec(r =>
    requires
        kibana::one_part(text@),
    ensures
        read_as(r, Some((kibana::literal_of(text@, false, Ty::Unknown), kibana::bound_of(kibana::literal_of(text@, false, Ty::Unknown), Ty::Unknown, text@)))),
)]
fn versioned(text: &str) -> Read {
    let (is, mut readings) = literal(text, false, Ty::Unknown);
    proof_decl! { let ghost made = readings@; }
    readings.push(Reading::Version);
    proof! {
        let of = kibana::stands_for(kibana::literal_of(text@, false, Ty::Unknown), Ty::Unknown);
        reveal(stands);
        assert(all_stand(made, of));
        assert forall|i: int| 0 <= i < readings@.len() implies stands(#[trigger] readings@[i], of.push(Stands::Version)[i]) by {
            if i < made.len() {
                assert(readings@[i] == made[i]);
            }
        }
    }
    Some((is, readings))
}

/// Whether a value stands so to an end of a range.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
    ensures
        forall|ss: Seq<Stands>, w: World, at: Scope, v: Value|
            #![trigger all_stand(end.1@, ss), worth(w, of.term, at, v)]
            admits(w.module, w.env) && all_stand(end.1@, ss) && worth(w, of.term, at, v) ==> true_when(w, r, at, is_ranged(w.env, w.module.tokenizers, Value::Time(w.run.now), v, of.ty, order, itself(end.0.means()), ss, second(w.env, why.name()))),
)]
fn beside_end(of: &Val, order: Order, end: (Literal, Vec<Reading>), why: &Unknown) -> Predicate {
    ordered(of, order, &end.0, end.1, why)
}

/// Whether a reading is one that only the index has.
#[verus_spec(r =>
    ensures
        forall|ss: Seq<Stands>| #[trigger] all_stand(all@, ss) ==> r == ss.contains(Stands::Unread),
)]
fn some_unread(all: &[Reading]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] all@[k]) is Unread),
        decreases all.len() - i
    ))]
    while i < all.len() {
        if matches!(all[i], Reading::Unread) {
            proof! {
                reveal(stands);
                assert forall|ss: Seq<Stands>| #[trigger] all_stand(all@, ss) implies ss.contains(Stands::Unread) by {
                    assert(stands(all@[i as int], ss[i as int]));
                    assert(ss[i as int] is Unread);
                }
            }
            return true;
        }
        i += 1;
    }
    proof! {
        reveal(stands);
        assert forall|ss: Seq<Stands>| #[trigger] all_stand(all@, ss) implies !ss.contains(Stands::Unread) by {
            if ss.contains(Stands::Unread) {
                let k = choose|k: int| 0 <= k < ss.len() && ss[k] == Stands::Unread;
                assert(stands(all@[k], ss[k]));
            }
        }
    }
    false
}

/// A text that only the index reads.
#[verus_spec(r =>
    ensures
        read_as(r, meaning::index_reads(text@)),
)]
fn index_reads(text: &str) -> Read {
    Some((Literal::Text(text.to_owned()), vec![unread()]))
}

/// A text as Kibana's own language reads it.
#[verus_spec(r =>
    ensures
        read_as(r, meaning::plainly_read(text@, quoted, ty)),
)]
fn plainly_read(text: &str, quoted: bool, ty: Ty) -> Read {
    Some(literal(text, quoted, ty))
}

/// A text as a number. `None` for one that is none.
#[verus_spec(r =>
    ensures
        match r {
            Some(it) => crate::indexed::number_in(text@) is Some && read_as(Some(it), Some((crate::indexed::Written::Text(text@), crate::indexed::beside(crate::indexed::Written::Text(text@), Ty::Double)))),
            None => crate::indexed::number_in(text@) is None,
        },
)]
fn number(text: &str) -> Option<(Literal, Vec<Reading>)> {
    let is = Literal::Text(text.to_owned());
    let readings = is.beside(Ty::Double);
    proof! {
        let ss = crate::indexed::beside(is.means(), Ty::Double);
        assert(all_stand(readings@, ss));
        assert(ss.len() == 1);
        assert(ss.contains(Stands::Unread) <==> ss[0] == Stands::Unread);
    }
    if some_unread(&readings) {
        return None;
    }
    Some((is, readings))
}

/// A text as a value of a type. The index does not fail for one that is none, as
/// it does for Kibana's own language.
#[verus_spec(r =>
    ensures
        read_as(r, meaning::read(text@, quoted, ty)),
)]
fn reads(text: &str, quoted: bool, ty: Ty) -> Read {
    match ty {
        Ty::Int | Ty::Long => {
            if beyond(text) || number(text).is_none() {
                return None;
            }
            plainly_read(text, quoted, ty)
        }
        Ty::Double => fraction(text),
        Ty::Bool => {
            if !same(text, "true") && !same(text, "false") {
                return None;
            }
            plainly_read(text, quoted, ty)
        }
        Ty::Ip => {
            if odd_network(text) || has_char(text, '%') {
                return index_reads(text);
            }
            let (is, readings) = literal(text, true, ty);
            proof! {
                let ss = kibana::stands_for(is.means(), ty);
                assert(all_stand(readings@, ss));
                assert(ss.contains(Stands::Unread) <==> ss[0] == Stands::Unread);
            }
            if some_unread(&readings) {
                return None;
            }
            Some((is, readings))
        }
        Ty::Time => dated(text),
        _ => plainly_read(text, quoted, ty),
    }
}

/// The same of a number with a fraction.
#[verus_spec(r =>
    ensures
        read_as(r, meaning::fraction(text@)),
)]
fn fraction(text: &str) -> Read {
    let plain = unsuffixed(&trimmed(text));
    match number(&plain) {
        // The index may keep the 24 bits of a `float`.
        Some(it) => {
            if many_digits(&plain) {
                index_reads(text)
            } else {
                Some(it)
            }
        }
        None => {
            if has_char(text, 'x')
                || has_char(text, 'X')
                || has_char(text, 'I')
                || has_char(text, 'N')
            {
                index_reads(text)
            } else {
                None
            }
        }
    }
}

/// The same of a time.
#[verus_spec(r =>
    ensures
        read_as(r, meaning::dated(text@)),
)]
fn dated(text: &str) -> Read {
    let (is, readings) = literal(text, true, Ty::Time);
    proof! { assert(all_stand(readings@, kibana::stands_for(is.means(), Ty::Time))); }
    if !some_unread(&readings) {
        return Some((is, readings));
    }
    match loose(text) {
        Loose::Millis(n) => {
            let is = Literal::Int(n);
            let readings = is.beside(Ty::Time);
            Some((is, readings))
        }
        Loose::Index => index_reads(text),
        Loose::Never => None,
    }
}

/// Whether a text has more than six digits.
#[verus_spec(r =>
    ensures
        r == (meaning::digits_in(text@) > 6),
)]
pub(crate) fn many_digits(text: &str) -> bool {
    let mut n: u8 = 0;
    proof! { assert(text@.take(0).len() == 0); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            n <= 7,
            n < 7 ==> meaning::digits_in(text@.take(iter.index() as int)) == n,
            n == 7 ==> meaning::digits_in(text@.take(iter.index() as int)) >= 7,
    ))]
    for c in text.chars() {
        proof! {
            let k = iter.index() as int;
            assert(text@.take(k + 1).drop_last() =~= text@.take(k));
            assert(text@.take(k + 1).last() == c);
        }
        if c.is_ascii_digit() && n < 7 {
            n += 1;
        }
    }
    proof! { assert(text@.take(text@.len() as int) =~= text@); }
    n > 6
}

/// A text without the blanks around it.
// unproved(library): what Unicode calls white space
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == meaning::trimmed(text@),
)]
fn trimmed(text: &str) -> String {
    text.trim().to_owned()
}

/// A number without the suffix that Java reads after one.
// unproved(vendor): how Java reads a number, which the measured cases hold
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == meaning::unsuffixed(text@),
)]
fn unsuffixed(text: &str) -> String {
    let plain = text.strip_suffix(['d', 'D', 'f', 'F']);
    let plain = plain.filter(|t| !t.starts_with("0x"));
    plain.unwrap_or(text).to_owned()
}

/// Whether a text is from `now`, or has date math in it.
// unproved(library): Verus has no specification of a search for a text
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::has_maths(text@),
)]
fn has_maths(text: &str) -> bool {
    text.starts_with("now") || text.contains("||")
}

/// How the index reads a text beside a date that no format of ours reads.
// unproved(vendor): measured on Elasticsearch, which the cases hold
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::loose_in(text@),
)]
fn loose(text: &str) -> Loose {
    let digits = text.trim_start_matches('-');
    if text.starts_with('-') && digits.len() == 4 {
        // A year before the first.
        return Loose::Index;
    }
    let whole = digits.bytes().all(|b| b.is_ascii_digit());
    if !digits.is_empty() && whole {
        // Milliseconds, but for the four digits of a year.
        return text.parse().map_or(Loose::Index, Loose::Millis);
    }
    let parted = digits.bytes().all(|b| b.is_ascii_digit() || b == b'.');
    let begun = digits.len() > 4 && digits.bytes().take(4).all(|b| b.is_ascii_digit());
    if begun || has_maths(text) || parted {
        Loose::Index
    } else {
        Loose::Never
    }
}

/// A regular expression whose groups have no options: a `?` after a parenthesis is
/// itself. `None` where that may be within quotes.
#[verus_spec(r =>
    ensures
        match r {
            Some(own) => meaning::grouped(body@) == Some(own@),
            None => meaning::grouped(body@) is None,
        },
)]
fn grouped(body: &str) -> Option<String> {
    let mut out = String::new();
    let (mut escaped, mut opened, mut any) = (false, false, false);
    proof! { assert(body@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == body@,
            meaning::grouping(body@.take(iter.index() as int)) == (out@, escaped, opened, any),
    ))]
    for c in body.chars() {
        proof! {
            let k = iter.index() as int;
            assert(body@.take(k + 1).drop_last() =~= body@.take(k));
            assert(body@.take(k + 1).last() == c);
        }
        if opened && c == '?' {
            out.push('\\');
            any = true;
        }
        out.push(c);
        opened = c == '(' && !escaped;
        escaped = c == '\\' && !escaped;
    }
    proof! { assert(body@.take(body@.len() as int) =~= body@); }
    if any && has_char(body, '"') {
        None
    } else {
        Some(out)
    }
}

/// What Lucene does with an expression, in the release under Graylog or the one now.
/// Both read `~` as "not", the one now as Elasticsearch asks it
/// (`DEPRECATED_COMPLEMENT`), as the module does.
// unproved(vendor): `opentide_lucene::regexp` is held to Lucene's own answers
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::taken(body@, old),
)]
fn taken(body: &str, old: bool) -> Taken {
    match check(body, if old { Stack::Es8 } else { Stack::Es9 }) {
        Verdict::Ok => Taken::Yes,
        Verdict::Invalid { .. } => Taken::No,
        _ => Taken::Unsure,
    }
}

/// A text in lower case, as the index lowers an expression.
// unproved(library): Unicode's lower case, as std has it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == meaning::lowered(text@),
)]
fn lowered(text: &str) -> String {
    text.to_lowercase()
}

/// A text as a time of Graylog's own field, whose one format is
/// `2024-03-06 10:17:36.123`.
#[verus_spec(r =>
    ensures
        read_as(r, meaning::stamped(text@)),
)]
fn stamp(text: &str) -> Read {
    match iso(text) {
        Some(iso) => reads(&iso, true, Ty::Time),
        None => {
            if has_maths(text) {
                reads(text, true, Ty::Time)
            } else {
                None
            }
        }
    }
}

/// The time in ISO 8601 that a text is in that format.
// unproved(vendor): the format is Graylog's, which the measured cases hold
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(iso) => meaning::iso_in(text@) == Some(iso@),
            None => meaning::iso_in(text@) is None,
        },
)]
fn iso(text: &str) -> Option<String> {
    let shape: String = text
        .chars()
        .map(|c| if c.is_ascii_digit() { '0' } else { c })
        .collect();
    let iso = text.replace(' ', "T");
    (shape == "0000-00-00 00:00:00.000" && instant(&iso).is_some()).then_some(iso)
}

// The proof takes what these read as it is.
#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;
    use opentide_lucene::Dialect;

    use super::{
        Loose, Schemed, Taken, begins, has_maths, held, is_wildcard, iso, loose, lowered, parsed,
        profile, schemed, taken, tell, trimmed, unsuffixed,
    };
    use crate::seal::{Connective, Place};
    use crate::session::{Refused, Session};

    /// What a session was told of a query's connectives.
    fn told(s: &Session<'_>) -> Vec<(Place, Connective, Vec<Place>)> {
        let shapes = s.outline().shapes.iter();
        shapes
            .map(|one| (one.at, one.what, one.of.clone()))
            .collect()
    }

    #[test]
    fn the_session_is_told_of_every_connective() {
        let query = "a:1 OR (b:2 AND NOT c:3)";
        let part = opentide_lucene::reading::read(query, Dialect::Elastic)
            .unwrap()
            .unwrap();
        let mut s = Session::new(profile(Dialect::Elastic), query);
        tell(&mut s, &part, Dialect::Elastic);
        assert_eq!(
            told(&s),
            [
                ((0, 24), Connective::Any, vec![(0, 3), (8, 23)]),
                ((8, 23), Connective::All, vec![(8, 11), (16, 23)]),
                ((16, 23), Connective::Not, vec![(20, 23)]),
            ]
        );
    }

    #[test]
    fn a_query_within_another_tells_its_connectives_where_they_are() {
        let inner = "a:1 AND b:2";
        let outer = format!("0123456789{inner}");
        let call = ByteSpan::new(0, outer.len());
        let mut s = Session::new(profile(Dialect::Elastic), &outer);
        assert!(held(&mut s, inner, call, Some(10), false).is_some());
        let of = vec![(10, 13), (18, 21)];
        assert_eq!(told(&s), [((10, 21), Connective::All, of)]);
    }

    #[test]
    fn a_name_begins_with_a_text() {
        assert!(begins("_id", "_"));
        assert!(begins("gl2_source_input", "gl2_"));
        assert!(!begins("source_ip", "_"));
        assert!(!begins("a_gl2_b", "gl2_"));
    }

    #[test]
    fn a_text_has_a_tree_none_or_no_clause() {
        let of = |text| parsed(text, Dialect::Elastic);
        assert!(matches!(of("a:1"), Ok(Some(_))));
        assert!(matches!(of(""), Ok(None)));
        assert!(matches!(of("a:("), Err(Refused::Syntax(Some(_), _))));
    }

    /// An expression whose automaton one release builds and the other refuses
    /// as too complex, which is neither taken nor refused here.
    #[test]
    fn the_releases_of_lucene_differ_in_what_is_too_complex() {
        assert!(matches!(taken("(abc){1,5000}", true), Taken::Unsure));
        assert!(matches!(taken("(abc){1,5000}", false), Taken::Yes));
    }

    /// `~` is the complement of what follows it, as the module reads it.
    #[test]
    fn a_complement_is_taken_in_both_releases() {
        for old in [true, false] {
            assert!(matches!(taken("~(foo)", old), Taken::Yes));
            assert!(matches!(taken("a~", old), Taken::No));
        }
    }

    #[test]
    fn the_schema_says_how_graylog_keeps_a_field() {
        assert!(matches!(schemed("source_ip"), Schemed::Plain));
        assert!(matches!(schemed("no_such_field"), Schemed::Plain));
        assert!(matches!(schemed("http_user_agent_analyzed"), Schemed::Cut));
        assert!(matches!(schemed("associated_user_name"), Schemed::Lowered));
    }

    #[test]
    fn ecs_has_some_fields_of_wildcards() {
        assert!(is_wildcard("process.command_line"));
        assert!(!is_wildcard("process.name"));
        assert!(!is_wildcard("no.such.field"));
    }

    #[test]
    fn java_reads_a_suffix_after_a_number() {
        assert_eq!(trimmed(" 1.5\t"), "1.5");
        for (text, number) in [
            ("1.5d", "1.5"),
            ("1F", "1"),
            ("1.5", "1.5"),
            ("0x1f", "0x1f"),
            ("1dd", "1d"),
        ] {
            assert_eq!(unsuffixed(text), number, "{text}");
        }
    }

    #[test]
    fn date_math_is_from_now_or_after_two_bars() {
        for of in ["now", "now-1d", "2024-01-01||/d"] {
            assert!(has_maths(of), "{of}");
        }
        for not in ["2024-01-01", "a now", "a|b", ""] {
            assert!(!has_maths(not), "{not}");
        }
    }

    #[test]
    fn a_text_that_is_no_date_may_still_be_a_time() {
        for (text, millis) in [("12345", 12345), ("-12345", -12345), ("1", 1)] {
            assert!(
                matches!(loose(text), Loose::Millis(n) if n == millis),
                "{text}"
            );
        }
        for index in ["-2024", "99999999999999999999", "2024-1-1", "1.5", "now-1d"] {
            assert!(matches!(loose(index), Loose::Index), "{index}");
        }
        for never in ["abc", "20-01"] {
            assert!(matches!(loose(never), Loose::Never), "{never}");
        }
    }

    #[test]
    fn lucene_takes_an_expression_or_not() {
        for old in [true, false] {
            assert!(matches!(taken("fo+", old), Taken::Yes));
            assert!(matches!(taken("(a", old), Taken::No));
        }
        assert_eq!(lowered(r"FO\D"), r"fo\d");
    }

    #[test]
    fn graylog_has_one_format_of_times() {
        assert_eq!(
            iso("2024-03-06 10:17:36.123").as_deref(),
            Some("2024-03-06T10:17:36.123")
        );
        for not in [
            "2024-03-06T10:17:36.123",
            "2024-03-06 10:17:36",
            "2024-13-06 10:17:36.123",
            "",
        ] {
            assert_eq!(iso(not), None, "{not}");
        }
    }
}
