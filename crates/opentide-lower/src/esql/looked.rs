//! `LOOKUP JOIN`.
//!
//! The join is proved in the frame of `staged` against `stages::lookup_command`: see
//! `looked_proof`.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Join, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal as decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::columns::{has_name, in_order};
#[cfg(verus_keep_ghost)]
use super::columns_proof::{texts_in, tidy};
use super::expr::{Column, Lower};
#[cfg(verus_keep_ghost)]
use super::expr::{Columns as Listed, open_name};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends, known_of, lemma_extends_refl, lemma_extends_trans};
#[cfg(verus_keep_ghost)]
use super::looked_proof::{
    Looked, covers_lookup, is_answered, is_index, is_named, lemma_gives_lookup, lemma_index_read,
    lemma_join_read, lemma_lookup_read, looked_columns, lookup_id, lookup_read, lookup_wide,
    under_names,
};
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, turned};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives};
#[cfg(verus_keep_ghost)]
use super::stages::Flow;
#[cfg(verus_keep_ghost)]
use super::stages::all_read;
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Ty, stored};
use crate::eql::value::decimal;
use crate::form::{Choice, Keys, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{adds, each_equal, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
use crate::words::{BoxRows, Clash, JoinKind, ListKey, MissingKey};

verus! {

/// Whether each name has a column under the mark, which reads the one of that name.
pub(super) open spec fn marks(of: Seq<(String, Term)>, names: Seq<Text>, mark: Text) -> bool {
    &&& of.len() == names.len()
    &&& forall|k: int|
        0 <= k < of.len() ==> (#[trigger] of[k]).0@ == mark + names[k] && forall|x: means::Term|
         #[trigger]
            says_term(of[k].1.formal(), x) ==> x == means::Term::Field(doubled(names[k]), None)
}

/// Whether each name is a pair of the row's column and of the one under the mark.
pub(super) open spec fn pairs_up(
    of: Seq<(Term, Term)>,
    cols: meaning::Columns,
    names: Seq<Text>,
    mark: Text,
) -> bool {
    &&& of.len() == names.len()
    &&& forall|k: int|
        0 <= k < of.len() ==> {
            &&& forall|x: means::Term| #[trigger]
                says_term((#[trigger] of[k]).0.formal(), x) ==> x == means::Term::Field(
                    meaning::stored(cols, names[k]),
                    None,
                )
            &&& forall|x: means::Term| #[trigger]
                says_term(of[k].1.formal(), x) ==> x == means::Term::Field(mark + names[k], None)
        }
}

/// Whether each name is the column of the index, or the row's own.
pub(super) open spec fn sets_read(
    of: Seq<(String, Term)>,
    cols: meaning::Columns,
    index: Text,
    names: Seq<Text>,
    mark: Text,
) -> bool {
    &&& of.len() == names.len()
    &&& forall|k: int|
        0 <= k < of.len() ==> (#[trigger] of[k]).0@ == doubled(names[k]) && forall|x: means::Term|
         #[trigger]
            says_term(of[k].1.formal(), x) ==> (x matches means::Term::Open(open) && open.id
                == lookup_id(index, names[k]) && (open.candidates matches Some(two) && two.len()
                == 2 && two[0] == means::Term::Field(mark + names[k], None) && two[1]
                == means::Term::Field(meaning::stored(cols, names[k]), None)))
}

/// Whether a name has no star: one with a star is no column.
pub(super) open spec fn is_one_name(name: Text) -> bool {
    !name.contains('*')
}

/// What the later commands read of the index: each of these names that is one column's and
/// not in `ON`.
pub(super) open spec fn reads_later(
    read: Seq<Text>,
    on_names: Seq<Text>,
    later: Seq<Text>,
) -> bool {
    forall|name: Text| #[trigger]
        read.contains(name) <==> later.contains(name) && is_one_name(name) && !on_names.contains(
            name,
        )
}

/// Whether one of these commands lists all columns that it gives.
pub(super) open spec fn is_listed_by(rest: Seq<Step>) -> bool {
    exists|i: int| 0 <= i < rest.len() && lists_all(#[trigger] rest[i].does)
}

/// Whether a command gives only columns that it lists: a `STATS`, or a `KEEP` without a pattern.
pub(super) open spec fn lists_all(does: Does) -> bool {
    match does {
        Does::Stats(of) => !of.is_inline,
        Does::Keep(of) => all_read(of@) && forall|i: int|
            0 <= i < of@.len() ==> (#[trigger] of@[i]).pieces@.len() <= 1,
        _ => false,
    }
}

/// What the lowering of a join says: that it gives the rows of the command, whatever its input
/// gives.
pub(super) open spec fn is_looked(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    r: Json,
    l: Looked,
) -> bool {
    let cols = cols_of(before.env);
    &&& after == (Lower { env: after.env, named: after.named, ..before })
    &&& after.env.series == before.env.series
    &&& cols_of(after.env) == looked_columns(cols, l)
    &&& forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols, series, turned(by, may))]
        gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) && covers_lookup(
            input,
            h,
            cols,
            l,
        ) && is_named(l, cols) && is_answered(h.t.env, l) && is_index(h.t.env, l) ==> lookup_wide(
            r,
            h,
            looked_columns(cols, l),
            series,
            may,
            l,
        ) && tidy(r, h, looked_columns(cols, l))
}

/// Whether a text is the mark of a join: `$lookup.`, a number and a dot.
pub(super) open spec fn is_mark(mark: Text) -> bool {
    exists|n: nat| mark == "$lookup."@ + #[trigger] decimal_text(n) + "."@
}

/// Whether this is how the lowering reads the join: its index and the columns of its `ON`, and
/// what the later commands name.
pub(super) open spec fn is_look_of(l: Looked, text: Text, join: Join, later: Seq<Text>) -> bool {
    &&& join.lookup matches Some(lookup) && l.index == meaning::source_at(text, lookup.index)
        && l.on == texts_in(lookup.on@)
    &&& reads_later(l.read, l.on, later)
    &&& "$lookup."@.is_prefix_of(l.mark)
    &&& is_mark(l.mark)
}

/// The names that some commands write, of those of the query.
pub(super) open spec fn names_of(names: Seq<Text>, rest: Seq<Step>) -> Seq<Text> {
    let (from, to) = (rest[0].names.0 as int, rest[rest.len() - 1].names.1 as int);
    if rest.len() > 0 && from <= to <= names.len() {
        names.subrange(from, to)
    } else {
        Seq::empty()
    }
}

/// The members of the join, one after the other.
proof fn lemma_join_node(
    left: Json,
    right: Json,
    bare: Json,
    j: Json,
    keys: Keys<(Term, Term)>,
    of: Seq<(Term, Term)>,
)
    requires
        keys.of() == of,
        keys.options() == seq![
            ("missing_key"@, MissingKey::Alone.formal()),
            ("list_key"@, ListKey::Missing.formal()),
        ],
        is_node(
            bare,
            "join"@,
            seq![
                ("kind"@, JoinKind::Left.formal()),
                ("left"@, left),
                ("right"@, right),
                ("on"@, each_equal(keys.of())),
            ] + keys.options(),
        ),
        adds(bare, j, seq![("clash"@, Clash::Left.chosen())]),
    ensures
        is_node(
            j,
            "join"@,
            seq![
                ("kind"@, JoinKind::Left.formal()),
                ("left"@, left),
                ("right"@, right),
                ("on"@, each_equal(of)),
                ("missing_key"@, MissingKey::Alone.formal()),
                ("list_key"@, ListKey::Missing.formal()),
                ("clash"@, Clash::Left.formal()),
            ],
        ),
{
    let first = seq![
        ("kind"@, JoinKind::Left.formal()),
        ("left"@, left),
        ("right"@, right),
        ("on"@, each_equal(of)),
    ] + keys.options();
    assert(is_node(j, "join"@, first + seq![("clash"@, Clash::Left.chosen())]));
    assert(first + seq![("clash"@, Clash::Left.chosen())] =~= seq![
        ("kind"@, JoinKind::Left.formal()),
        ("left"@, left),
        ("right"@, right),
        ("on"@, each_equal(of)),
        ("missing_key"@, MissingKey::Alone.formal()),
        ("list_key"@, ListKey::Missing.formal()),
        ("clash"@, Clash::Left.formal()),
    ]);
}

} // verus!
/// Whether a name has a star.
#[verus_spec(r =>
    ensures
        r == !is_one_name(name@),
)]
fn has_star(name: &str) -> bool {
    let all = super::columns::chars_of(name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == name@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] all@[k] != '*',
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == '*' {
            proof! { assert(name@[i as int] == '*'); }
            return true;
        }
        i += 1;
    }
    false
}

/// The names that are read of an index beside those of `ON`, each once.
#[verus_spec(r =>
    ensures
        reads_later(texts_in(r@), texts_in(on@), texts_in(later@)),
)]
fn read_of(on: &[String], later: &[String]) -> Vec<String> {
    let mut read: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= later@.len(),
            reads_later(texts_in(read@), texts_in(on@), texts_in(later@).take(i as int)),
        decreases later@.len() - i,
    ))]
    while i < later.len() {
        let name = &later[i];
        proof_decl! {
            let ghost before = texts_in(read@);
            let ghost seen = texts_in(later@).take(i as int);
        }
        proof! {
            assert(texts_in(later@).take(i + 1) =~= seen.push(name@));
            assert forall|n: Text| #[trigger] seen.push(name@).contains(n)
                <==> seen.contains(n) || n == name@ by {
                if seen.contains(n) {
                    assert(seen.push(name@)[seen.index_of(n)] == n);
                }
                assert(seen.push(name@)[seen.len() as int] == name@);
            }
        }
        if !has_star(name) && !has_name(on, name) && !has_name(&read, name) {
            read.push(name.clone());
            proof! {
                assert(texts_in(read@) =~= before.push(name@));
                assert forall|n: Text| #[trigger] before.push(name@).contains(n)
                    <==> before.contains(n) || n == name@ by {
                    if before.contains(n) {
                        assert(before.push(name@)[before.index_of(n)] == n);
                    }
                    assert(before.push(name@)[before.len() as int] == name@);
                }
            }
        }
        i += 1;
    }
    proof! { assert(texts_in(later@).take(i as int) =~= texts_in(later@)); }
    proof_decl! { let ghost found = texts_in(read@); }
    let r = in_order(read);
    proof! {
        assert forall|n: Text| #[trigger] texts_in(r@).contains(n) <==> found.contains(n) by {
            assert(texts_in(r@).to_set().contains(n) == found.to_set().contains(n));
        }
    }
    r
}

/// The names of `ON`, and then those that are read.
#[verus_spec(r =>
    ensures
        texts_in(r@) == texts_in(on@) + texts_in(read@),
)]
fn both(on: &[String], read: &[String]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= on@.len(),
            texts_in(all@) =~= texts_in(on@).take(i as int),
        decreases on@.len() - i,
    ))]
    while i < on.len() {
        all.push(on[i].clone());
        proof! {
            assert(texts_in(on@).take(i + 1) =~= texts_in(on@).take(i as int).push(on@[i as int]@));
        }
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= read@.len(),
            texts_in(all@) =~= texts_in(on@) + texts_in(read@).take(i as int),
        decreases read@.len() - i,
    ))]
    while i < read.len() {
        proof_decl! { let ghost before = texts_in(all@); }
        all.push(read[i].clone());
        proof! {
            assert(texts_in(read@).take(i + 1)
                =~= texts_in(read@).take(i as int).push(read@[i as int]@));
            assert(texts_in(all@) =~= before.push(read@[i as int]@));
        }
        i += 1;
    }
    all
}

/// Each name as a module has it.
#[verus_spec]
fn all_stored(names: &[String]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        all.push(stored(&names[i]));
        i += 1;
    }
    all
}

/// The name of a column of the index while the two are joined.
#[verus_spec(r =>
    ensures
        r@ == mark@ + name@,
)]
fn marked(mark: &str, name: &str) -> String {
    let mut own = String::new();
    own.push_str(mark);
    own.push_str(name);
    proof! { assert(own@ =~= mark@ + name@); }
    own
}

/// The names that the columns of the index have under the mark.
#[verus_spec(r =>
    ensures
        texts_in(r@) == texts_in(names@).map_values(|n: Text| mark@ + n),
)]
fn marked_names(names: &[String], mark: &str) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == mark@ + names@[k]@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        all.push(marked(mark, &names[i]));
        i += 1;
    }
    proof! {
        assert(texts_in(all@) =~= texts_in(names@).map_values(|n: Text| mark@ + n));
    }
    all
}

/// The columns of the index under the mark.
#[verus_spec(r =>
    ensures
        marks(r@, texts_in(names@), mark@),
)]
fn under_mark(names: &[String], mark: &str) -> Vec<(String, Term)> {
    let mut all: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            marks(all@, texts_in(names@).take(i as int), mark@),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        all.push((
            marked(mark, &names[i]),
            Term::field(&stored(&names[i]), None),
        ));
        i += 1;
    }
    proof! { assert(texts_in(names@).take(i as int) =~= texts_in(names@)); }
    all
}

/// The mark of a join: no column of another has it.
#[verus_spec(r =>
    ensures
        "$lookup."@.is_prefix_of(r@),
        is_mark(r@),
)]
fn mark_of(n: usize) -> String {
    let mut mark = String::new();
    mark.push_str("$lookup.");
    decimal(n as u64, &mut mark);
    mark.push('.');
    proof! {
        reveal_strlit(".");
        assert(mark@ =~= "$lookup."@ + decimal_text(n as u64 as nat) + "."@);
        let head = "$lookup."@;
        assert(mark@.take(head.len() as int) =~= head);
    }
    mark
}

#[verus_verify]
impl Lower<'_> {
    /// The columns of `ON` of a row, each with that of the index.
    #[verus_spec(r =>
        ensures
            pairs_up(r@, cols_of(self.env), texts_in(names@), mark@),
    )]
    fn on_both(&self, names: &[String], mark: &str) -> Vec<(Term, Term)> {
        let mut all: Vec<(Term, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                pairs_up(all@, cols_of(self.env), texts_in(names@).take(i as int), mark@),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let left = self.env.column(&names[i]).stored;
            all.push((
                Term::field(&left, None),
                Term::field(&marked(mark, &names[i]), None),
            ));
            i += 1;
        }
        proof! { assert(texts_in(names@).take(i as int) =~= texts_in(names@)); }
        all
    }

    /// Each column that is read: the index's, or the row's own where the index has none of
    /// that name. Two joins may read one name, and only one of the two indices have it, so
    /// the open value names the index.
    #[verus_spec(r =>
        ensures
            sets_read(r@, cols_of(self.env), index@, texts_in(names@), mark@),
    )]
    fn read_either(&self, index: &str, names: &[String], mark: &str) -> Vec<(String, Term)> {
        let mut all: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                sets_read(all@, cols_of(self.env), index@, texts_in(names@).take(i as int), mark@),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let left = self.env.column(&names[i]).stored;
            let mut of = String::new();
            of.push_str(index);
            of.push(':');
            of.push_str(&names[i]);
            proof! { assert(of@ =~= index@.push(':') + names@[i as int]@); }
            let why = self.unknown("lookup", Some(&of));
            let (theirs, own) = (
                Term::field(&marked(mark, &names[i]), None),
                Term::field(&left, None),
            );
            let term = Term::open(&why, theirs, own);
            all.push((stored(&names[i]), term));
            i += 1;
        }
        proof! { assert(texts_in(names@).take(i as int) =~= texts_in(names@)); }
        all
    }

    /// Nothing says what type a column of the index has.
    #[verus_spec(
        ensures
            *final(self) == (Lower { env: final(self).env, ..*old(self) }),
            cols_of(final(self).env).known == cols_of(old(self).env).known.union_prefer_right(
                Map::new(
                    texts_in(names@).to_set(),
                    |n: Text| super::stages::column_of(n, Ty::Unknown, false),
                ),
            ),
            cols_of(final(self).env) == (meaning::Columns {
                known: cols_of(final(self).env).known,
                ..cols_of(old(self).env)
            }),
            final(self).env.series == old(self).env.series,
    )]
    fn forget_types(&mut self, names: &[String]) {
        let mut i = 0;
        proof_decl! {
            let ghost before = cols_of(self.env);
            let ghost make = |n: Text| super::stages::column_of(n, Ty::Unknown, false);
        }
        proof! {
            assert(before.known =~= before.known.union_prefer_right(
                Map::new(texts_in(names@).take(0).to_set(), make),
            ));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                make == |n: Text| super::stages::column_of(n, Ty::Unknown, false),
                before == cols_of(old(self).env),
                *self == (Lower { env: self.env, ..*old(self) }),
                cols_of(self.env).known == before.known.union_prefer_right(
                    Map::new(texts_in(names@).take(i as int).to_set(), make),
                ),
                cols_of(self.env) == (meaning::Columns { known: cols_of(self.env).known, ..before }),
                self.env.series == old(self).env.series,
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let column = Column::made(&names[i], Ty::Unknown, false);
            self.env.columns.insert(names[i].clone(), column);
            proof! {
                let (some, more) = (
                    texts_in(names@).take(i as int),
                    texts_in(names@).take(i + 1),
                );
                let name = names@[i as int]@;
                assert(more =~= some.push(name));
                assert forall|n: Text| #[trigger] more.to_set().contains(n)
                    <==> some.to_set().contains(n) || n == name by {
                    if some.contains(n) {
                        assert(more[some.index_of(n)] == n);
                    }
                    assert(more[i as int] == name);
                }
                assert(cols_of(self.env).known =~= before.known.union_prefer_right(
                    Map::new(more.to_set(), make),
                ));
            }
            i += 1;
        }
        proof! { assert(texts_in(names@).take(i as int) =~= texts_in(names@)); }
    }

    /// A join with the columns of an index that are read.
    ///
    /// For every table that its input may give, it gives what `stages::lookup_command` says, in
    /// any order, on every name that is read.
    #[verus_spec(r =>
        ensures
            is_looked(*old(self), *final(self), plan.formal(), r.formal(), Looked {
                index: index@,
                on: texts_in(on@),
                read: texts_in(read@),
                mark: mark@,
            }),
    )]
    fn looked(
        &mut self,
        plan: Plan,
        at: ByteSpan,
        index: &str,
        on: &[String],
        read: &[String],
        mark: &str,
    ) -> Plan {
        proof_decl! {
            let ghost cols = cols_of(self.env);
            let ghost input = plan.formal();
            let ghost l = Looked {
                index: index@,
                on: texts_in(on@),
                read: texts_in(read@),
                mark: mark@,
            };
        }
        let all = both(on, read);
        let stored = all_stored(&all);
        proof_decl! { let ghost columns = crate::made::each(stored@); }
        let source = Plan::reference(index, stored);
        proof_decl! { let ghost first = source.formal(); }
        let set = under_mark(&all, mark);
        proof_decl! { let ghost marks = set@; }
        let none: Vec<String> = Vec::new();
        proof! { assert(none@ =~= Seq::empty()); }
        let table = source.project(set, none);
        proof_decl! { let ghost second = table.formal(); }
        let pairs = self.on_both(on, mark);
        proof_decl! { let ghost equal = pairs@; }
        let keys = Keys::By(
            pairs,
            Choice::of(MissingKey::Alone),
            Some(Choice::of(ListKey::Missing)),
        );
        proof_decl! { let ghost given = keys; }
        let joined = Plan::join(JoinKind::Left, plan, table, keys);
        proof_decl! { let ghost bare = joined.formal(); }
        let joined = joined.clash(Clash::Left);
        proof_decl! { let ghost third = joined.formal(); }
        let joined = joined.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost dressed = joined.formal(); }
        let set = self.read_either(index, read, mark);
        proof_decl! { let ghost sets = set@; }
        self.forget_types(read);
        let gone = marked_names(&all, mark);
        proof! { assert(texts_in(gone@) =~= under_names(l)); }
        proof_decl! { let ghost dropped = gone@; }
        let r = joined.remapped(set, gone);
        proof! {
            assert(cols_of(self.env) == looked_columns(cols, l));
            lemma_join_node(input, second, bare, third, given, equal);
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies
                lookup_read(p, input, cols, l) by {
                assert forall|q: means::Plan| #[trigger] says_plan(second, q) implies
                    super::looked_proof::index_read(q, l) by {
                    lemma_index_read(first, columns, second, marks, l, q);
                }
                assert forall|q: means::Plan| #[trigger] says_plan(dressed, q) implies
                    super::looked_proof::join_read(q, input, cols, l) by {
                    crate::made::lemma_dressed_plan(dressed, third, q);
                    lemma_join_read(input, second, third, equal, cols, l, q);
                }
                lemma_lookup_read(dressed, r.formal(), sets, dropped, input, cols, l, p);
            }
            assert forall|h: How, series: bool, by: Turns, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols, series, turned(by, may))]
                gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols)
                    && covers_lookup(input, h, cols, l) && is_named(l, cols)
                    && is_answered(h.t.env, l) && is_index(h.t.env, l) implies lookup_wide(
                    r.formal(), h, looked_columns(cols, l), series, may, l,
                ) && tidy(r.formal(), h, looked_columns(cols, l)) by {
                lemma_gives_lookup(input, r.formal(), h, cols, series, by, may, l);
            }
        }
        r
    }

    /// Whether a later command lists all columns that it gives, so that what the result shows
    /// of the index is named.
    #[verus_spec(r =>
        ensures
            r == is_listed_by(rest@),
    )]
    fn is_listed(rest: &[Step]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= rest@.len(),
                forall|k: int| 0 <= k < i ==> !lists_all(#[trigger] rest@[k].does),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() {
            let all = match &rest[i].does {
                Does::Stats(of) => !of.is_inline,
                Does::Keep(of) => match Self::patterns(of) {
                    Some((_, patterns)) => {
                        proof! {
                            let texts = super::stages::piece_texts(of@);
                            assert forall|k: int| 0 <= k < of@.len() implies (#[trigger] texts[k]).len()
                                == of@[k].pieces@.len() by {}
                            if patterns@.len() > 0 {
                                let k = choose|k: int| 0 <= k < of@.len() && (#[trigger] texts[k]).len() > 1;
                                assert(of@[k].pieces@.len() > 1);
                            } else {
                                assert forall|k: int| 0 <= k < of@.len() implies (#[trigger] of@[k]).pieces@.len()
                                    <= 1 by {
                                    assert(texts[k].len() == of@[k].pieces@.len());
                                }
                            }
                        }
                        patterns.is_empty()
                    }
                    None => false,
                },
                _ => false,
            };
            if all {
                proof! { assert(lists_all(rest@[i as int].does)); }
                return true;
            }
            i += 1;
        }
        false
    }

    /// The names that these commands write.
    #[verus_spec(r =>
        ensures
            texts_in(r@) == names_of(texts_in(self.names@), rest@),
    )]
    fn later(&self, rest: &[Step]) -> &[String] {
        let n = rest.len();
        if n == 0 {
            proof! { assert(self.names@.subrange(0, 0) =~= Seq::empty()); }
            return vstd::slice::slice_subrange(self.names, 0, 0);
        }
        let (from, to) = (rest[0].names.0, rest[n - 1].names.1);
        if from <= to && to <= self.names.len() {
            proof! {
                assert(texts_in(self.names@.subrange(from as int, to as int))
                    =~= texts_in(self.names@).subrange(from as int, to as int));
            }
            vstd::slice::slice_subrange(self.names, from, to)
        } else {
            vstd::slice::slice_subrange(self.names, 0, 0)
        }
    }

    /// `LOOKUP JOIN`.
    ///
    /// The join of its index is proved against `stages::lookup_command`. Where no later command
    /// lists what it gives, or the join is on a condition, the engine is asked of the whole.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            final(self).env.series == old(self).env.series,
            old(self).aggs is None ==> final(self).aggs is None && final(self).carried == old(
                self,
            ).carried && final(self).last_cut == old(self).last_cut,
            join.lookup is Some && is_listed_by(rest@) ==> exists|l: Looked|
                is_look_of(l, old(self).text@, *join, names_of(texts_in(old(self).names@), rest@))
                    && #[trigger] is_looked(*old(self), *final(self), plan.formal(), r.formal(), l),
    )]
    pub(super) fn lookup(&mut self, plan: Plan, at: ByteSpan, join: &Join, rest: &[Step]) -> Plan {
        // The columns a result shows must be known: those the later commands
        // name, up to one that lists all it gives.
        let (Some(lookup), true) = (&join.lookup, Self::is_listed(rest)) else {
            self.env.open = true;
            self.env.ecs = false;
            self.env.columns.forget();
            let args = self.given(&join.parts);
            proof! {
                broadcast use {lemma_extends_refl, lemma_extends_trans};
            }
            return self.boxed_stage(at, &join.name, args, BoxRows::Any, vec![plan], None);
        };
        proof_decl! {
            let ghost before = *self;
            let ghost input = plan.formal();
        }
        let index = self.of(lookup.index);
        let read = read_of(&lookup.on, self.later(rest));
        self.named = self.named.wrapping_add(1);
        let mark = mark_of(self.named);
        proof_decl! {
            let ghost l = Looked {
                index: index@,
                on: texts_in(lookup.on@),
                read: texts_in(read@),
                mark: mark@,
            };
            let ghost named = *self;
        }
        let r = self.looked(plan, at, &index, &lookup.on, &read, &mark);
        proof! {
            broadcast use {lemma_extends_refl, lemma_extends_trans};
            assert(extends(before, named));
            assert(is_looked(named, *self, input, r.formal(), l));
            assert(is_looked(before, *self, input, r.formal(), l));
            assert(is_look_of(l, before.text@, *join, names_of(texts_in(before.names@), rest@)));
        }
        r
    }
}
