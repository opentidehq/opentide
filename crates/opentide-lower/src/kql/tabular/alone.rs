//! `T | search "word"` (#5243): the walk that is proved. What the proof is said of is in
//! `kql::found_alone`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::TABLE;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::found_alone::{lemma_searched_stage, lemma_word_says_dressed, lone_word, notes};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::finds::text_alone;
use crate::kql::searched;
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{lemma_open, lemma_walked, walks_stage_by};
#[cfg(verus_keep_ghost)]
use crate::kql::tagged::is_map;
use crate::kql::tree::{Called, Expr, Says, Stage};
use crate::kql::types::{Table, Type};

/// The word that is the whole of what a `search` looks for.
#[verus_spec(r =>
    ensures
        r matches Some(w) ==> text_alone(*of) == Some(w@) && lone_word(w@),
        r is None ==> !(text_alone(*of) matches Some(s) && lone_word(s)),
)]
pub(super) fn word_alone(of: &Expr) -> Option<&str> {
    let Says::Literal(literal) = &of.says else {
        return None;
    };
    match &literal.value {
        Some((Constant::Text(text), _)) => {
            if searched::is_lone_word(text) {
                Some(text)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// What the column `$table` is set to, where the lowering knows what the rows are called.
#[verus_spec(r =>
    ensures
        r is None == (called is Unsaid),
        r matches Some(of) ==> notes(of, *called),
)]
pub(super) fn note(called: &Called) -> Option<Term> {
    match called {
        Called::Table(name) | Called::Named(name) => Some(Term::text(name)),
        Called::OfEvent => Some(Term::field("$source", None)),
        Called::Unsaid => None,
    }
}

#[verus_verify]
impl Kql<'_> {
    /// A `search` as a stage: where it looks for a word alone in a row that is tested whole, the
    /// rows that have it, each with what they are called in `$table`, which is what
    /// [`Self::any_search_stage`] makes of it too; any other as that does.
    #[verus_spec(r =>
        requires
            of.is matches crate::kql::tree::Does::Search(e, a, c) && e == exact && match a {
                Some(a) => asks == Some(&a),
                None => asks is None,
            } && c == *called,
        ensures
            walks_stage_by(ordered, *old(self), table, *final(self), r, *of),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proof reads the order")
    )]
    pub(super) fn search_stage(
        &mut self,
        of: &Stage,
        table: Table,
        exact: bool,
        asks: Option<&Expr>,
        called: &Called,
        ordered: bool,
    ) -> Table {
        proof_decl! { let ghost was = table; }
        let word = match asks {
            Some(asks) => word_alone(asks),
            None => None,
        };
        let told = searched::is_told(&table.columns, table.open);
        let (Some(asks), Some(word), Some(note), true) = (asks, word, note(called), told) else {
            let r = self.other_stage(of, table);
            proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
            return r;
        };
        proof_decl! { let ghost noted = note; }
        let at = self.s.place(asks.at);
        let test = searched::word_anywhere(self.s.followed(), word, exact);
        proof_decl! { let ghost bare = test; }
        let test = test.at(at, self.s.via());
        proof_decl! { let ghost meets = test; }
        let kept = table.plan.filter(test);
        proof_decl! { let ghost found = kept; }
        let set = vec![(TABLE.to_owned(), note)];
        proof_decl! { let ghost pairs = set@; }
        let plan = kept.map(set);
        let mut columns = table.columns;
        columns.insert(0, (TABLE.to_owned(), Type::Str));
        let r = Table {
            plan,
            columns,
            ..table
        };
        proof! {
            assert(known(r.columns@) =~= seq![("$$table"@, Type::Str)] + known(was.columns@));
            assert(is_map(plan.formal(), found.formal(), pairs));
            lemma_word_says_dressed(self.s.follows().says().rows, exact, word@, bare, meets);
            lemma_searched_stage(*self, was, r, *of, exact, *asks, *called, meets, found, pairs);
            lemma_walked(ordered, *old(self), was, *self, r, *of);
        }
        r
    }
}
