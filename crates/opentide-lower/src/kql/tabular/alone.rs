//! `T | search "word"` (#5243): the walk that is proved. What the proof is said of is in
//! `kql::found_alone`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use crate::form::Constant;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::found_alone::{lemma_searched_stage, lemma_word_says_dressed, lone_word};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::finds::text_alone;
use crate::kql::searched;
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{lemma_open, lemma_walked, walks_stage_by};
use crate::kql::tree::{Expr, Says, Stage};
use crate::kql::types::Table;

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

#[verus_verify]
impl Kql<'_> {
    /// A `search` as a stage: the rows that have a word in some column where it looks for a
    /// word alone, which is what [`Self::searched`] makes of it too; any other as before.
    #[verus_spec(r =>
        requires
            of.is matches crate::kql::tree::Does::Search(e, a) && e == exact && match a {
                Some(a) => asks == Some(&a),
                None => asks is None,
            },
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
        ordered: bool,
    ) -> Table {
        proof_decl! { let ghost was = table; }
        let word = match asks {
            Some(asks) => word_alone(asks),
            None => None,
        };
        let (Some(asks), Some(word)) = (asks, word) else {
            let r = self.other_stage(of, table);
            proof! { lemma_open(ordered, *old(self), was, *self, r, *of); }
            return r;
        };
        let at = self.s.place(asks.at);
        let test = searched::word_anywhere(self.s.followed(), word, exact);
        proof_decl! { let ghost bare = test; }
        let test = test.at(at, self.s.via());
        proof_decl! { let ghost meets = test; }
        let plan = table.plan.filter(test);
        let r = Table { plan, ..table };
        proof! {
            lemma_word_says_dressed(self.s.follows().says().rows, exact, word@, bare, meets);
            lemma_searched_stage(*self, was, r, *of, exact, *asks, meets, plan);
            lemma_walked(ordered, *old(self), was, *self, r, *of);
        }
        r
    }
}
