//! Columns that are asked for, as a list the code can hold: some, or every one
//! but some. [`Columns`](opentide_semantics::demand::Columns) has what each
//! step does to them.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::{Columns, read_from, stems};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::apart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::staying_names;
#[cfg(verus_keep_ghost)]
use opentide_semantics::merged_near::before_names;

use crate::module::Naming;
#[cfg(verus_keep_ghost)]
use crate::view::{first_at, lemma_first_at, named, names_of, naming_of, renames_of};

/// Columns that are asked for.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Asked {
    /// Whether it is every column but those named, and not those alone.
    pub but: bool,
    /// The columns named.
    pub names: Vec<String>,
    /// Whether it is the whole row, with the order its columns stand in.
    pub whole: bool,
}

verus! {

/// Whether a list has a name.
pub open spec fn lists(of: Seq<String>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i])@ == name
}

/// What it is to the definition.
pub open spec fn asked_of(of: Asked) -> Columns {
    Columns { names: ISet::new(|c: Seq<char>| lists(of.names@, c) != of.but), whole: of.whole }
}

/// The name a column of the right of a `join` has.
pub open spec fn goes_by(names: Seq<(Seq<char>, Seq<char>)>, c: Seq<char>) -> Seq<char> {
    if first_at(names, c) >= 0 {
        names[first_at(names, c)].1
    } else {
        c
    }
}

/// So `named` has it.
proof fn lemma_goes_by(names: Seq<(Seq<char>, Seq<char>)>, c: Seq<char>)
    ensures
        named(names).contains_key(c) == (first_at(names, c) >= 0),
        named(names).contains_key(c) ==> named(names)[c] == goes_by(names, c),
{
    lemma_first_at(names, c);
    let keys = Seq::new(names.len(), |i: int| names[i].0);
    if first_at(names, c) >= 0 {
        assert(keys[first_at(names, c)] == c);
        assert(keys.to_set().contains(c));
    } else if keys.to_set().contains(c) {
        let i = choose|i: int| 0 <= i < keys.len() && keys[i] == c;
        assert(names[i].0 == c);
    }
}

} // verus!

/// Whether a list has a name.
#[verus_spec(r =>
    ensures
        r == lists(of@, name@),
)]
pub(crate) fn has_name(of: &Vec<String>, name: &str) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k])@ != name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].as_str() == name {
            proof! { assert(of@[i as int]@ == name@); }
            return true;
        }
        i += 1;
    }
    false
}

/// Puts a name in a list, once.
#[verus_spec(
    ensures
        forall|c: Seq<char>| #[trigger] lists(final(of)@, c) == (lists(old(of)@, c) || c == name@),
)]
pub(crate) fn add_name(of: &mut Vec<String>, name: &str) {
    if !has_name(of, name) {
        proof_decl! { let ghost before = of@; }
        of.push(name.to_owned());
        proof! {
            assert forall|c: Seq<char>| #[trigger] lists(of@, c) == (lists(before, c) || c == name@) by {
                if lists(before, c) {
                    let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i])@ == c;
                    assert(of@[i]@ == c);
                }
                if c == name@ {
                    assert(of@[before.len() as int]@ == c);
                }
                if lists(of@, c) {
                    let i = choose|i: int| 0 <= i < of@.len() && (#[trigger] of@[i])@ == c;
                    if i < before.len() {
                        assert(before[i]@ == c);
                    }
                }
            }
        }
    }
}

/// The names of a list that another has too, or that it hasn't.
#[verus_spec(r =>
    ensures
        forall|c: Seq<char>| #[trigger] lists(r@, c) == (lists(of@, c) && lists(other@, c) == there),
)]
fn those(of: &Vec<String>, other: &Vec<String>, there: bool) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|c: Seq<char>| #[trigger] lists(out@, c) ==> lists(of@, c) && lists(other@, c) == there,
            forall|k: int| 0 <= k < i && lists(other@, (#[trigger] of@[k])@) == there ==> lists(out@, of@[k]@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if has_name(other, of[i].as_str()) == there {
            proof! { assert(lists(of@, of@[i as int]@)); }
            add_name(&mut out, of[i].as_str());
        }
        i += 1;
    }
    out
}

/// The names of two lists.
#[verus_spec(r =>
    ensures
        forall|c: Seq<char>| #[trigger] lists(r@, c) == (lists(a@, c) || lists(b@, c)),
)]
fn both(a: &Vec<String>, b: &Vec<String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    add_all(&mut out, a);
    add_all(&mut out, b);
    out
}

/// Puts the names of a list behind those of another, whether it has them or not.
#[verus_spec(
    ensures
        forall|c: Seq<char>| #[trigger] lists(final(out)@, c) == (lists(old(out)@, c) || lists(of@, c)),
)]
pub(crate) fn append(out: &mut Vec<String>, of: &Vec<String>) {
    proof_decl! { let ghost before = out@; }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == before.len() + i,
            forall|k: int| 0 <= k < before.len() ==> #[trigger] out@[k] == before[k],
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[before.len() + k])@ == of@[k]@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(of[i].clone());
        i += 1;
    }
    proof! {
        assert forall|c: Seq<char>| #[trigger] lists(out@, c) == (lists(before, c) || lists(of@, c)) by {
            if lists(before, c) {
                let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k])@ == c;
                assert(out@[k]@ == c);
            }
            if lists(of@, c) {
                let k = choose|k: int| 0 <= k < of@.len() && (#[trigger] of@[k])@ == c;
                assert(out@[before.len() + k]@ == c);
            }
            if lists(out@, c) {
                let k = choose|k: int| 0 <= k < out@.len() && (#[trigger] out@[k])@ == c;
                if k >= before.len() {
                    assert(out@[before.len() + (k - before.len())]@ == of@[k - before.len()]@);
                    assert(of@[k - before.len()]@ == c);
                }
            }
        }
    }
}

/// Puts the names of a list in another.
#[verus_spec(
    ensures
        forall|c: Seq<char>| #[trigger] lists(final(out)@, c) == (lists(old(out)@, c) || lists(of@, c)),
)]
fn add_all(out: &mut Vec<String>, of: &Vec<String>) {
    proof_decl! { let ghost before = out@; }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|c: Seq<char>| #[trigger] lists(out@, c) ==> lists(before, c) || lists(of@, c),
            forall|c: Seq<char>| #[trigger] lists(before, c) ==> lists(out@, c),
            forall|k: int| 0 <= k < i ==> lists(out@, (#[trigger] of@[k])@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(lists(of@, of@[i as int]@)); }
        add_name(out, of[i].as_str());
        i += 1;
    }
}

#[verus_verify]
impl Asked {
    /// None.
    #[verus_spec(r =>
        ensures
            !r.but,
            asked_of(r) == Columns::none(),
    )]
    pub(crate) fn none() -> Asked {
        let r = Asked {
            but: false,
            names: Vec::new(),
            whole: false,
        };
        proof! { assert(asked_of(r).names =~= Columns::none().names); }
        r
    }

    /// The whole row.
    #[verus_spec(r =>
        ensures
            asked_of(r) == Columns::all(),
    )]
    pub(crate) fn all() -> Asked {
        let r = Asked {
            but: true,
            names: Vec::new(),
            whole: true,
        };
        proof! { assert(asked_of(r).names =~= Columns::all().names); }
        r
    }

    /// These and those.
    #[verus_spec(r =>
        ensures
            asked_of(r) == asked_of(*self).and(asked_of(*other)),
    )]
    pub(crate) fn and(&self, other: &Asked) -> Asked {
        let names = match (self.but, other.but) {
            (false, false) => both(&self.names, &other.names),
            (true, false) => those(&self.names, &other.names, false),
            (false, true) => those(&other.names, &self.names, false),
            (true, true) => those(&self.names, &other.names, true),
        };
        let r = Asked {
            but: self.but || other.but,
            names,
            whole: self.whole || other.whole,
        };
        proof! { assert(asked_of(r).names =~= asked_of(*self).and(asked_of(*other)).names); }
        r
    }

    /// These but for some.
    #[verus_spec(r =>
        ensures
            asked_of(r) == asked_of(*self).but(ISet::new(|c: Seq<char>| lists(names@, c))),
    )]
    pub(crate) fn but(&self, names: &Vec<String>) -> Asked {
        let left = if self.but {
            both(&self.names, names)
        } else {
            those(&self.names, names, false)
        };
        let r = Asked {
            but: self.but,
            names: left,
            whole: self.whole,
        };
        proof! {
            assert(asked_of(r).names =~= asked_of(*self).but(ISet::new(|c: Seq<char>| lists(names@, c))).names);
        }
        r
    }

    /// Those of these that stay when some are kept and some dropped.
    #[verus_spec(r =>
        ensures
            asked_of(r) == asked_of(*self).among(staying_names(
                match *keep {
                    Some(keep) => Some(naming_of(keep)),
                    None => None,
                },
                naming_of(*drop),
            )),
    )]
    pub(crate) fn staying(&self, keep: &Option<Naming>, drop: &Naming) -> Asked {
        let few = match keep {
            Some(keep) if keep.like.is_empty() => Asked {
                but: false,
                names: those(&keep.names, &self.names, !self.but),
                whole: self.whole,
            },
            _ => Asked {
                but: self.but,
                names: both(&self.names, &Vec::new()),
                whole: self.whole,
            },
        };
        let r = few.but(&drop.names);
        proof! {
            lemma_names(drop.names);
            if keep is Some {
                lemma_names(keep->Some_0.names);
                assert(names_of(keep->Some_0.like).len() == keep->Some_0.like@.len());
            }
            assert(asked_of(r).names =~= asked_of(*self).among(staying_names(
                match *keep {
                    Some(keep) => Some(naming_of(keep)),
                    None => None,
                },
                naming_of(*drop),
            )).names);
        }
        r
    }
}

verus! {

/// A list has the names the definition's has.
pub(crate) proof fn lemma_names(of: Vec<String>)
    ensures
        forall|c: Seq<char>| #[trigger] names_of(of).contains(c) == lists(of@, c),
{
    assert forall|c: Seq<char>| #[trigger] names_of(of).contains(c) == lists(of@, c) by {
        if names_of(of).contains(c) {
            let i = choose|i: int| 0 <= i < names_of(of).len() && names_of(of)[i] == c;
            assert(of@[i]@ == c);
        }
        if lists(of@, c) {
            let i = choose|i: int| 0 <= i < of@.len() && (#[trigger] of@[i])@ == c;
            assert(names_of(of)[i] == c);
        }
    }
}

} // verus!

/// Where a name stands first among some pairs.
#[verus_spec(r =>
    ensures
        r matches Some(i) ==> first_at(renames_of(*names), c@) == i && i < names@.len(),
        r is None ==> first_at(renames_of(*names), c@) < 0,
)]
fn first_of(names: &Vec<(String, String)>, c: &str) -> Option<usize> {
    proof! { lemma_first_at(renames_of(*names), c@); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            renames_of(*names).len() == names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] renames_of(*names)[k]).0 != c@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! { assert(renames_of(*names)[i as int].0 == names@[i as int].0@); }
        if names[i].0.as_str() == c {
            proof! { lemma_first_at(renames_of(*names), c@); }
            return Some(i);
        }
        i += 1;
    }
    proof! { lemma_first_at(renames_of(*names), c@); }
    None
}

#[verus_verify]
impl Asked {
    /// The columns that these are before some get another name.
    #[verus_spec(r =>
        requires
            apart(named(renames_of(*names))),
        ensures
            asked_of(r) == before_names(named(renames_of(*names)), asked_of(*self)),
    )]
    pub(crate) fn before(&self, names: &Vec<(String, String)>) -> Asked {
        proof_decl! { let ghost all = renames_of(*names); }
        let mut out: Vec<String> = Vec::new();
        let mut i: usize = 0;
        // Those that keep their name.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.names@.len(),
                all == renames_of(*names),
                forall|c: Seq<char>| #[trigger] lists(out@, c) ==> lists(self.names@, goes_by(all, c)),
                forall|k: int| 0 <= k < i && first_at(all, (#[trigger] self.names@[k])@) < 0
                    ==> lists(out@, self.names@[k]@),
            decreases self.names@.len() - i,
        ))]
        while i < self.names.len() {
            if first_of(names, self.names[i].as_str()).is_none() {
                proof! { assert(lists(self.names@, self.names@[i as int]@)); }
                add_name(&mut out, self.names[i].as_str());
            }
            i += 1;
        }
        // Those that get one of these.
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= names@.len(),
                all == renames_of(*names),
                all.len() == names@.len(),
                forall|c: Seq<char>| #[trigger] lists(out@, c) ==> lists(self.names@, goes_by(all, c)),
                forall|k: int| 0 <= k < self.names@.len() && first_at(all, (#[trigger] self.names@[k])@) < 0
                    ==> lists(out@, self.names@[k]@),
                forall|k: int| 0 <= k < j && lists(self.names@, goes_by(all, (#[trigger] all[k]).0))
                    ==> lists(out@, all[k].0),
            decreases names@.len() - j,
        ))]
        while j < names.len() {
            proof! { assert(all[j as int] == (names@[j as int].0@, names@[j as int].1@)); }
            if let Some(at) = first_of(names, names[j].0.as_str()) {
                proof! { assert(all[at as int] == (names@[at as int].0@, names@[at as int].1@)); }
                if has_name(&self.names, names[at].1.as_str()) {
                    add_name(&mut out, names[j].0.as_str());
                }
            }
            proof! { lemma_first_at(all, all[j as int].0); }
            j += 1;
        }
        let r = Asked {
            but: self.but,
            names: out,
            whole: self.whole,
        };
        proof! {
            let to = before_names(named(all), asked_of(*self));
            assert forall|c: Seq<char>| #[trigger] lists(out@, c) == lists(self.names@, goes_by(all, c)) by {
                lemma_first_at(all, c);
                if lists(self.names@, goes_by(all, c)) {
                    if first_at(all, c) >= 0 {
                        assert(all[first_at(all, c)].0 == c);
                    } else {
                        let k = choose|k: int| 0 <= k < self.names@.len() && (#[trigger] self.names@[k])@ == c;
                        assert(lists(out@, self.names@[k]@));
                    }
                }
            }
            assert forall|c: Seq<char>| asked_of(r).names.contains(c) == #[trigger] to.names.contains(c) by {
                lemma_goes_by(all, c);
                assert(lists(out@, c) == lists(self.names@, goes_by(all, c)));
            }
            assert(asked_of(r).names =~= to.names);
        }
        r
    }

    /// Those that a name may be read from.
    #[verus_spec(r =>
        ensures
            !r.but,
            asked_of(r) == stems(name@),
    )]
    pub(crate) fn stems(name: &String) -> Asked {
        let mut out: Vec<String> = Vec::new();
        let mut before = String::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == name@,
                before@ == name@.take(it.index@ as int),
                forall|c: Seq<char>| #[trigger] lists(out@, c) ==> read_from(name@, c),
                forall|k: int| 0 < k < it.index@ && name@[k] == '.' ==> lists(out@, #[trigger] name@.take(k)),
        ))]
        for c in name.chars() {
            if c == '.' && !before.is_empty() {
                add_name(&mut out, before.as_str());
            }
            before.push(c);
            proof! { assert(name@.take(it.index@ as int).push(c) =~= name@.take(it.index@ as int + 1)); }
        }
        add_name(&mut out, name.as_str());
        let r = Asked {
            but: false,
            names: out,
            whole: false,
        };
        proof! {
            assert forall|c: Seq<char>| lists(out@, c) == #[trigger] read_from(name@, c) by {
                if read_from(name@, c) && c != name@ {
                    assert(name@.take(c.len() as int) == c);
                    assert(lists(out@, name@.take(c.len() as int)));
                }
            }
            assert(asked_of(r).names =~= stems(name@).names);
        }
        r
    }
}
