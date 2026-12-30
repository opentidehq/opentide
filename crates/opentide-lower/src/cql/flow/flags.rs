//! `bitfield:extractFlags()`: a field for each flag, set as the page says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{assign_all, assigned, bit, whole};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, text_of, there};
#[cfg(verus_keep_ghost)]
use super::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::fields_set::{each_of, lemma_with_named};
#[cfg(verus_keep_ghost)]
use super::layouts::{columns_of, sets_in, with_all};
#[cfg(verus_keep_ghost)]
use super::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::puts::sets_as;
#[cfg(verus_keep_ghost)]
use super::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::{Says, Shape, alike, asked, changes, event_of, fit};

verus! {

/// What fields set one after another hold, where no name is set twice.
pub proof fn lemma_assign_apart(e: Event, to: Seq<(Text, Value)>, name: Text)
    requires
        forall|i: int, j: int|
            #![trigger to[i], to[j]]
            0 <= i < to.len() && 0 <= j < to.len() && to[i].0 == to[j].0 ==> i == j,
    ensures
        forall|i: int|
            0 <= i < to.len() && (#[trigger] to[i]).0 == name ==> assign_all(e, to)(name)
                == or_else(to[i].1, e(name)),
        (forall|i: int| 0 <= i < to.len() ==> (#[trigger] to[i]).0 != name) ==> assign_all(e, to)(
            name,
        ) == e(name),
    decreases to.len(),
{
    if to.len() > 0 {
        let less = to.drop_last();
        assert forall|i: int, j: int|
            #![trigger less[i], less[j]]
            0 <= i < less.len() && 0 <= j < less.len() && less[i].0 == less[j].0 implies i == j by {
            assert(less[i] == to[i] && less[j] == to[j]);
        }
        lemma_assign_apart(e, less, name);
        let (last, v) = to.last();
        let before = assign_all(e, less);
        assert(assign_all(e, to) == assigned(before, last, v));
        assert forall|i: int| 0 <= i < to.len() && (#[trigger] to[i]).0 == name implies assign_all(
            e,
            to,
        )(name) == or_else(to[i].1, e(name)) by {
            if i == to.len() - 1 {
                assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]).0
                    != name by {
                    assert(less[k] == to[k]);
                }
            } else {
                assert(less[i] == to[i]);
                assert(to[to.len() - 1].0 != name);
            }
        }
        if forall|i: int| 0 <= i < to.len() ==> (#[trigger] to[i]).0 != name {
            assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]).0 != name by {
                assert(less[k] == to[k]);
            }
            assert(to[to.len() - 1].0 != name);
        }
    }
}

/// Fields that are set to no number leave the columns the same in any order.
pub proof fn lemma_sets_unnumbered(cols: Layout, names: Seq<Text>)
    ensures
        sets_in(cols, unnumbered(names)) == (Layout {
            made: cols.made.union(names.to_set().map(|n: Text| column_of(n))),
            numbers: cols.numbers.difference(names.to_set().map(|n: Text| column_of(n))),
            lists: cols.lists.difference(names.to_set().map(|n: Text| column_of(n))),
            ..cols
        }),
    decreases names.len(),
{
    let of = |n: Text| column_of(n);
    let all = names.to_set().map(of);
    if names.len() == 0 {
        assert(unnumbered(names) =~= Seq::empty());
        assert(all =~= Set::empty()) by {
            assert(names.to_set() =~= Set::empty());
        }
        assert(cols.made.union(all) =~= cols.made);
        assert(cols.numbers.difference(all) =~= cols.numbers);
        assert(cols.lists.difference(all) =~= cols.lists);
    } else {
        let less = names.drop_last();
        lemma_sets_unnumbered(cols, less);
        assert(unnumbered(names).drop_last() =~= unnumbered(less));
        assert(unnumbered(names).last() == (names.last(), false));
        assert(names =~= less.push(names.last()));
        assert(names.to_set() =~= less.to_set().insert(names.last())) by {
            less.lemma_push_to_set_commute(names.last());
        }
        let few = less.to_set().map(of);
        assert(all =~= few.insert(column_of(names.last()))) by {
            assert forall|c: Text| #[trigger]
                all.contains(c) <==> few.insert(column_of(names.last())).contains(c) by {
                if all.contains(c) {
                    let n = choose|n: Text| names.to_set().contains(n) && c == of(n);
                    if n != names.last() {
                        assert(less.to_set().contains(n));
                    }
                }
                if few.contains(c) {
                    let n = choose|n: Text| less.to_set().contains(n) && c == of(n);
                    assert(names.to_set().contains(n));
                }
                assert(names.to_set().contains(names.last()));
            }
        }
        let c = column_of(names.last());
        assert(cols.made.union(few).insert(c) =~= cols.made.union(all));
        assert(cols.numbers.difference(few).remove(c) =~= cols.numbers.difference(all));
        assert(cols.lists.difference(few).remove(c) =~= cols.lists.difference(all));
    }
}

/// What a flag's field gets, from what the field of the number holds: `"true"` or
/// `"false"` by the bit, nothing for a missing field and, with `onlyTrue`, for a bit
/// that is not set; `open` where no module reads the bits.
pub open spec fn flag_says(
    number: Text,
    at: nat,
    only_true: bool,
    open: spec_fn(Asked) -> Value,
) -> Says {
    |q: Asked|
        {
            let v = field(q, number);
            if !there(v) {
                Value::Missing
            } else {
                match held_number(v) {
                    Some(n) => if bit(n, at) {
                        Value::Str("true"@)
                    } else if only_true {
                        Value::Missing
                    } else {
                        Value::Str("false"@)
                    },
                    None => open(q),
                }
            }
        }
}

/// Fields that get their flags' values are what `extractFlags()` says. `set` is the
/// flags in the order in which the module sets them, and `opens` what each gets where
/// no module reads the bits.
pub proof fn lemma_flags_sets(
    names: Names,
    s: Shape,
    number: Text,
    flags: Seq<(nat, Text)>,
    only_true: bool,
    set: Seq<(nat, Text)>,
    opens: spec_fn(int) -> spec_fn(Asked) -> Value,
    says: spec_fn(int) -> Says,
)
    requires
        number.len() > 0,
        named_apart(flags),
        forall|i: int| 0 <= i < flags.len() ==> (#[trigger] flags[i]).1.len() > 0,
        forall|k: int| 0 <= k < set.len() ==> flags.contains(#[trigger] set[k]),
        forall|i: int| 0 <= i < flags.len() ==> set.contains(#[trigger] flags[i]),
        forall|k: int|
            #![trigger says(k)]
            0 <= k < set.len() ==> says(k) == (|q: Asked|
                or_else(flag_says(number, set[k].0, only_true, opens(k))(q), field(q, set[k].1))),
    ensures
        sets_as(
            names,
            s,
            unnumbered(flag_names(set)),
            each_of(says, set.len()),
            flags_done(number, flags, only_true),
        ),
{
    let to = unnumbered(flag_names(set));
    let values = each_of(says, set.len());
    let does = flags_done(number, flags, only_true);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        changes(
            ground(w),
            does,
            was,
            with_all(was, to, values(asked(ground(w), s.query, s.cols, row))),
        )
    } by {
        let g = ground(w);
        let q = asked(g, s.query, s.cols, row);
        let was = event_of(g, s.query, s.cols, row);
        lemma_flags_row(g, q, was, number, flags, only_true, set, opens, says);
    }
}

/// The same of one row.
proof fn lemma_flags_row(
    g: crate::told::plans::Ground,
    q: Asked,
    was: Event,
    number: Text,
    flags: Seq<(nat, Text)>,
    only_true: bool,
    set: Seq<(nat, Text)>,
    opens: spec_fn(int) -> spec_fn(Asked) -> Value,
    says: spec_fn(int) -> Says,
)
    requires
        number.len() > 0,
        forall|name: Text| name.len() > 0 ==> #[trigger] was(name) == field(q, name),
        named_apart(flags),
        forall|i: int| 0 <= i < flags.len() ==> (#[trigger] flags[i]).1.len() > 0,
        forall|k: int| 0 <= k < set.len() ==> flags.contains(#[trigger] set[k]),
        forall|i: int| 0 <= i < flags.len() ==> set.contains(#[trigger] flags[i]),
        forall|k: int|
            #![trigger says(k)]
            0 <= k < set.len() ==> says(k) == (|q: Asked|
                or_else(flag_says(number, set[k].0, only_true, opens(k))(q), field(q, set[k].1))),
    ensures
        changes(
            g,
            flags_done(number, flags, only_true),
            was,
            with_all(was, unnumbered(flag_names(set)), each_of(says, set.len())(q)),
        ),
{
    let to = unnumbered(flag_names(set));
    let values = each_of(says, set.len())(q);
    let does = flags_done(number, flags, only_true);
    let new = with_all(was, to, values);
    assert(was(number) == field(q, number));
    // What the fields hold behind the node, from the flag that each name has.
    let read = !(there(was(number)) && held_number(was(number)) is None);
    assert forall|i: int, n: Text|
        read && 0 <= i < flags.len() && n == (#[trigger] flags[i]).1 implies #[trigger] new(n)
        == or_else(flag_value(was(number), flags[i].0, only_true, Value::Missing), was(n)) by {
        lemma_with_named(was, to, values, n);
        let k = last_of(columns_of(to), column_of(n));
        assert(set.contains(flags[i]));
        let at = set.index_of(flags[i]);
        assert(to[at].0 == n);
        assert(k >= 0);
        assert(set[k].1 == n);
        assert(flags.contains(set[k]));
        let j = flags.index_of(set[k]);
        assert(flags[j].1 == flags[i].1);
        assert(set[k] == flags[i]);
        assert(says(k) == (|q: Asked|
            or_else(flag_says(number, set[k].0, only_true, opens(k))(q), field(q, set[k].1))));
        assert(flags[i].1.len() > 0);
        assert(was(n) == field(q, n));
    }
    assert forall|n: Text| !flag_names(flags).contains(n) implies #[trigger] new(n) == was(n) by {
        lemma_with_named(was, to, values, n);
        let k = last_of(columns_of(to), column_of(n));
        if k >= 0 {
            assert(flags.contains(set[k]));
            let j = flags.index_of(set[k]);
            assert(flag_names(flags)[j] == n);
        }
    }
    if there(was(number)) && held_number(was(number)) is None {
        assert(does(g, was, new)) by {
            assert forall|n: Text|
                n.len() > 0 && !flag_names(flags).to_set().contains(n) implies #[trigger] new(n)
                == was(n) by {
                assert(!flag_names(flags).contains(n));
            }
        }
    } else if !there(was(number)) {
        assert forall|n: Text| n.len() > 0 implies #[trigger] was(n) == new(n) by {
            if flag_names(flags).contains(n) {
                let i = flag_names(flags).index_of(n);
                assert(flags[i].1 == n);
            }
        }
        assert(does(g, was, was));
    } else {
        let v = was(number);
        let n0 = held_number(v)->0;
        let written = flags.map_values(
            |o: (nat, Text)|
                (
                    o.1,
                    if bit(n0, o.0) {
                        Value::Str("true"@)
                    } else if only_true {
                        Value::Missing
                    } else {
                        Value::Str("false"@)
                    },
                ),
        );
        let made = assign_all(was, written);
        assert forall|i: int, j: int|
            #![trigger written[i], written[j]]
            0 <= i < written.len() && 0 <= j < written.len() && written[i].0
                == written[j].0 implies i == j by {
            assert(flags[i].1 == flags[j].1);
        }
        assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == new(n) by {
            lemma_assign_apart(was, written, n);
            if flag_names(flags).contains(n) {
                let i = flag_names(flags).index_of(n);
                assert(flags[i].1 == n);
                assert(written[i].0 == n);
                assert(new(n) == or_else(
                    flag_value(was(number), flags[i].0, only_true, Value::Missing),
                    was(n),
                ));
            } else {
                assert forall|k: int| 0 <= k < written.len() implies (#[trigger] written[k]).0
                    != n by {
                    assert(flag_names(flags)[k] == flags[k].1);
                }
            }
        }
        assert(whole(text_of(v)) == Some(n0));
        assert(does(g, was, made));
        assert(alike(made, new));
    }
}

/// The value a flag gives for a number that a module reads.
pub open spec fn flag_value(number: Value, at: nat, only_true: bool, open: Value) -> Value {
    if !there(number) {
        Value::Missing
    } else {
        match held_number(number) {
            Some(n) => if bit(n, at) {
                Value::Str("true"@)
            } else if only_true {
                Value::Missing
            } else {
                Value::Str("false"@)
            },
            None => open,
        }
    }
}

} // verus!
