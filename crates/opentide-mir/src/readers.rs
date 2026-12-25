//! Which sources a module reads: those that a `source` or `alerts` node names,
//! wherever it stands (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{is_named, is_read};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{alert_parts, holds_part};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::named;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, At, Way, at, part_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use crate::check::named_once;
#[cfg(verus_keep_ghost)]
use crate::gathered::{among, lemma_holds};
use crate::gathered::{of_parts, of_plans, roots_of_alert};
use crate::module::{Module, Plan};
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
#[cfg(verus_keep_ghost)]
use crate::source::_VERUS_VERIFIED_is_one;
#[cfg(verus_keep_ghost)]
use crate::source::all_named;
use crate::source::{Named, is_one, read_names};
#[cfg(verus_keep_ghost)]
use crate::view::{module_of, names_of};
use crate::walk::Found;

/// The names that one node reads.
#[verus_verify]
pub(crate) struct Reader {
    /// As they are written.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "the contracts say what was read of it")
    )]
    pub(crate) names: Vec<String>,
    /// The same, read.
    pub(crate) read: Vec<Named>,
}

verus! {

/// Whether one of some nodes reads a source.
pub open(crate) spec fn read_by(of: Seq<Reader>, source: Text) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] named(names_of(of[i].names), source)
}

/// Whether what they say was read right.
pub open(crate) spec fn all_right(of: Seq<Reader>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> all_named((#[trigger] of[i]).read@, names_of(of[i].names))
}

/// Whether these are the nodes of a module that read.
pub open(crate) spec fn reads_for(m: Module, of: Seq<Reader>) -> bool {
    &&& all_right(of)
    &&& forall|source: Text| #[trigger] read_by(of, source) == is_read(module_of(m), source)
}

/// Whether one of the first `n` parts names a source.
spec fn named_in(all: Seq<Found<'_>>, n: int, source: Text) -> bool {
    exists|k: int| 0 <= k < n && is_named(part_of((#[trigger] all[k]).part), source)
}

/// Whether one of the first `n` lists has a part that does.
spec fn named_among(all: Seq<Vec<Found<'_>>>, n: int, source: Text) -> bool {
    exists|i: int| 0 <= i < n && named_in((#[trigger] all[i])@, all[i]@.len() as int, source)
}

/// With one node more.
proof fn lemma_one_more(of: Seq<Reader>, one: Reader, source: Text)
    ensures
        read_by(of.push(one), source) == (read_by(of, source) || named(
            names_of(one.names),
            source,
        )),
{
    let all = of.push(one);
    if read_by(of, source) {
        let i = choose|i: int| 0 <= i < of.len() && #[trigger] named(names_of(of[i].names), source);
        assert(all[i] == of[i]);
    }
    assert(all[of.len() as int] == one);
    if read_by(all, source) {
        let i = choose|i: int|
            0 <= i < all.len() && #[trigger] named(names_of(all[i].names), source);
        if i < of.len() {
            assert(all[i] == of[i]);
        }
    }
}

/// A source is read when a part that a module holds names it.
proof fn lemma_is_read(m: opentide_semantics::module::Module, source: Text)
    ensures
        is_read(m, source) == exists|of: formal::Part| #[trigger]
            holds_part(m, of) && is_named(of, source),
{
    if is_read(m, source) {
        if exists|place: At| #[trigger] at(m, place) is Some && is_named(at(m, place)->0, source) {
            let place = choose|place: At| #[trigger]
                at(m, place) is Some && is_named(at(m, place)->0, source);
            assert(holds_part(m, at(m, place)->0));
        } else {
            let parts = alert_parts(m.alert->0);
            let (i, way) = choose|i: int, way: Way|
                0 <= i < parts.len() && #[trigger] part_at(parts[i].0, way) is Some && is_named(
                    part_at(parts[i].0, way)->0,
                    source,
                );
            assert(holds_part(m, part_at(parts[i].0, way)->0));
        }
    }
}

} // verus!

/// The names a part reads.
#[verus_spec(r =>
    ensures
        match r {
            Some(names) => forall|source: Text| #[trigger] is_named(part_of(of), source)
                == named(names_of(names), source),
            None => forall|source: Text| !#[trigger] is_named(part_of(of), source),
        },
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn names_in(of: Part<'_>) -> Option<Vec<String>> {
    let Part::Plan(p) = of else {
        return None;
    };
    match p {
        Plan::Source { names, .. } => {
            let mut all: Vec<String> = Vec::with_capacity(names.len());
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= names@.len(),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == names@[k]@,
                decreases names@.len() - i,
            ))]
            while i < names.len() {
                all.push(names[i].clone());
                i += 1;
            }
            proof! { assert(names_of(all) =~= names_of(*names)); }
            Some(all)
        }
        Plan::Alerts { rule, .. } => {
            proof! { reveal_strlit("alerts:"); }
            let mut name = "alerts:".to_owned();
            name.push_str(rule);
            let mut all: Vec<String> = Vec::new();
            all.push(name);
            proof! { assert(names_of(all) =~= seq!["alerts:"@ + rule@]); }
            Some(all)
        }
        _ => None,
    }
}

/// Adds the nodes of some parts that read.
#[verus_spec(
    requires
        all_right(old(out)@),
    ensures
        all_right(final(out)@),
        forall|source: Text| #[trigger] read_by(final(out)@, source) == (read_by(old(out)@, source)
            || named_in(all@, all@.len() as int, source)),
)]
fn add_readers(out: &mut Vec<Reader>, all: &Vec<Found<'_>>) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all_right(out@),
            forall|source: Text| #[trigger] read_by(out@, source) == (read_by(old(out)@, source)
                || named_in(all@, i as int, source)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost was = out@; }
        let found = names_in(all[i].part);
        proof_decl! { let ghost of = part_of(all@[i as int].part); }
        proof! {
            assert forall|source: Text| #[trigger] named_in(all@, i + 1, source) == (named_in(
                all@, i as int, source) || is_named(of, source)) by {
                if named_in(all@, i as int, source) {
                    let k = choose|k: int| 0 <= k < i && is_named(
                        part_of((#[trigger] all@[k]).part), source);
                    assert(0 <= k < i + 1);
                }
            }
        }
        if let Some(names) = found {
            let read = read_names(&names);
            let one = Reader { names, read };
            proof! {
                assert forall|source: Text| #[trigger] read_by(was.push(one), source) == (read_by(
                    old(out)@, source) || named_in(all@, i + 1, source)) by {
                    lemma_one_more(was, one, source);
                    assert(is_named(of, source) == named(names_of(names), source));
                    assert(read_by(was, source) == (read_by(old(out)@, source) || named_in(
                        all@, i as int, source)));
                }
            }
            out.push(one);
        }
        i += 1;
    }
}

/// The same of some lists of them.
#[verus_spec(
    requires
        all_right(old(out)@),
    ensures
        all_right(final(out)@),
        forall|source: Text| #[trigger] read_by(final(out)@, source) == (read_by(old(out)@, source)
            || named_among(all@, all@.len() as int, source)),
)]
fn add_all(out: &mut Vec<Reader>, all: &Vec<Vec<Found<'_>>>) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all_right(out@),
            forall|source: Text| #[trigger] read_by(out@, source) == (read_by(old(out)@, source)
                || named_among(all@, i as int, source)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! {
            assert forall|source: Text| #[trigger] named_among(all@, i + 1, source) == (named_among(
                all@, i as int, source) || named_in(all@[i as int]@, all@[i as int]@.len() as int, source)) by {
                if named_among(all@, i as int, source) {
                    let k = choose|k: int| 0 <= k < i && named_in(
                        (#[trigger] all@[k])@, all@[k]@.len() as int, source);
                    assert(0 <= k < i + 1);
                }
            }
        }
        add_readers(out, &all[i]);
        i += 1;
    }
}

/// The nodes of a module that read.
#[verus_spec(r =>
    requires
        named_once(*m),
    ensures
        reads_for(*m, r@),
)]
pub(crate) fn readers(m: &Module) -> Vec<Reader> {
    let all = of_plans(&m.plans);
    let roots = roots_of_alert(&m.alert);
    let above = of_parts(&roots);
    let mut out: Vec<Reader> = Vec::new();
    add_all(&mut out, &all);
    add_all(&mut out, &above);
    proof! {
        let it = module_of(*m);
        assert forall|source: Text| #[trigger] read_by(out@, source) == is_read(it, source) by {
            lemma_is_read(it, source);
            if exists|of: formal::Part| #[trigger] holds_part(it, of) && is_named(of, source) {
                let of = choose|of: formal::Part| #[trigger] holds_part(it, of) && is_named(of, source);
                lemma_holds(it, m.plans, all@, above@, of);
                if among(all@, of) {
                    let (i, k) = choose|i: int, k: int| 0 <= i < all@.len() && 0 <= k < all@[i]@.len()
                        && part_of((#[trigger] all@[i]@[k]).part) == of;
                    assert(named_in(all@[i]@, all@[i]@.len() as int, source));
                } else {
                    let (i, k) = choose|i: int, k: int| 0 <= i < above@.len() && 0 <= k < above@[i]@.len()
                        && part_of((#[trigger] above@[i]@[k]).part) == of;
                    assert(named_in(above@[i]@, above@[i]@.len() as int, source));
                }
            }
            if named_among(all@, all@.len() as int, source) {
                let i = choose|i: int| 0 <= i < all@.len() && named_in(
                    (#[trigger] all@[i])@, all@[i]@.len() as int, source);
                let k = choose|k: int| 0 <= k < all@[i]@.len() && is_named(
                    part_of((#[trigger] all@[i]@[k]).part), source);
                let of = part_of(all@[i]@[k].part);
                assert(among(all@, of));
                lemma_holds(it, m.plans, all@, above@, of);
            }
            if named_among(above@, above@.len() as int, source) {
                let i = choose|i: int| 0 <= i < above@.len() && named_in(
                    (#[trigger] above@[i])@, above@[i]@.len() as int, source);
                let k = choose|k: int| 0 <= k < above@[i]@.len() && is_named(
                    part_of((#[trigger] above@[i]@[k]).part), source);
                let of = part_of(above@[i]@[k].part);
                assert(among(above@, of));
                lemma_holds(it, m.plans, all@, above@, of);
            }
        }
    }
    out
}

/// Whether one of some nodes reads a source.
#[verus_spec(r =>
    requires
        all_right(of@),
    ensures
        r == read_by(of@, source@),
)]
pub(crate) fn any_reads(of: &Vec<Reader>, source: &str) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all_right(of@),
            forall|k: int| 0 <= k < i ==> !#[trigger] named(names_of(of@[k].names), source@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(all_named(of@[i as int].read@, names_of(of@[i as int].names))); }
        proof_with! { Ghost(names_of(of@[i as int].names)) }
        let ours = is_one(&of[i].read, source);
        if ours {
            return true;
        }
        i += 1;
    }
    false
}
