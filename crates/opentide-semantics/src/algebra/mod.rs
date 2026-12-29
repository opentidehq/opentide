//! The algebra of the MIR's semantics: the facts every translation proof
//! shares, stated once over this crate's own spec functions, so that a proof
//! cites them by path instead of proving them again, and so that RFC 0040's
//! e-graph can cite the same lemmas for its rewrite rules.
//!
//! Specifications and lemmas only, and nothing here names a language or a
//! lowering. Each module is called by its path (`kleene::lemma_push(..)`),
//! never glob-imported.
//!
//! | Module | Holds |
//! | --- | --- |
//! | `kleene` | Kleene's tables (`all`, `any`, `not`, `settle`) as an algebra: of none, one, two, a part more, lists joined or flattened or reordered, De Morgan, a part that settles or decides |
//! | `seqs` | filters, takes, flattens and counts of any `Seq<A>`: all or none kept, a part more, mapped, flattened, reordered, the first `n`, `each_row` of rows of one item |
//! | `values` | `one`, `listed`, `key`, `as_keys`, `two_to` and `as_text` of a list of one |
//! | `tests` | what `test::test` gives, as the combination of its comparisons and then its options: a negated test, a test of n values as `any` or `all` of n one-value tests, a missing tested value, a comparison with its sides swapped |
//! | `preds` | predicates that give the same at every place (`equal_pred`): congruence, De Morgan, `not` twice, `settle`, a negated or settled test |

pub mod kleene;
#[cfg(verus_keep_ghost)]
pub mod preds;
pub mod seqs;
#[cfg(verus_keep_ghost)]
pub mod tests;
pub mod values;
