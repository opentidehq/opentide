//! What the group of a `GROUP-BY` or a `DISTINCT` needs of its keys as a whole: whether
//! one holds a list, and the names of the module's own that some are grouped by.
//!
//! What is proved: each is what `grouped_keys` says, for all keys.
use vstd::prelude::*;

use super::column::{Column, Holds};
#[cfg(verus_keep_ghost)]
use super::given::sorts;
use super::glyphs::{lower, starts};
#[cfg(verus_keep_ghost)]
use super::grouped_columns::has_column_name;
#[cfg(verus_keep_ghost)]
use super::grouped_keys::{g_name, has_such_name, joined, name_end};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::names::own_name;
#[cfg(verus_keep_ghost)]
use super::results;

/// Whether a key holds a list.
#[verus_spec(r => ensures r == results::has_list(sorts(keys@)))]
pub fn holds_list(keys: &[Column]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] sorts(keys@)[j]).holds is List),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        if matches!(keys[i].holds, Holds::List) {
            proof! { assert(sorts(keys@)[i as int].holds is List); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a key has a name that begins as those of the module's own groups do.
#[verus_spec(r => ensures r == has_such_name(sorts(keys@)))]
pub fn has_group_name(keys: &[Column]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            forall|j: int| 0 <= j < i ==> !meaning::starts((#[trigger] sorts(keys@)[j]).name, "$g"@),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        if starts(&keys[i].name, "$g") {
            proof! { assert(meaning::starts(sorts(keys@)[i as int].name, "$g"@)); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a key has a name that begins, in any case, as that of a column that no page
/// names does.
#[verus_spec(r => ensures r == has_column_name(sorts(keys@)))]
pub fn has_column_like(keys: &[Column]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            forall|j: int| 0 <= j < i ==> !meaning::starts(meaning::lower((#[trigger] sorts(keys@)[j]).name), "$f"@),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let small = lower(&keys[i].name);
        proof! { assert(sorts(keys@)[i as int].name == keys@[i as int].name@); }
        if starts(&small, "$f") {
            proof! { assert(meaning::starts(meaning::lower(sorts(keys@)[i as int].name), "$f"@)); }
            return true;
        }
        i += 1;
    }
    false
}

/// What the group calls a function of rows that the columns call `name`. `long` says that
/// a key has a name as those of columns that no page names: such a name is then followed
/// by the names of all keys, so that it is none of them.
#[verus_spec(r =>
    requires
        long == has_column_name(sorts(keys@)),
    ensures
        r@ == if long && meaning::starts(name@, "$"@) {
            name@ + joined(sorts(keys@), sorts(keys@).len() as int)
        } else {
            name@
        },
)]
pub fn counted_as(keys: &[Column], name: &str, long: bool) -> String {
    let mut all = name.to_owned();
    if long && starts(name, "$") {
        let mut i = 0;
        proof! { assert(all@ =~= name@ + joined(sorts(keys@), 0)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                all@ == name@ + joined(sorts(keys@), i as int),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            all.push_str(&keys[i].name);
            proof! {
                assert(sorts(keys@)[i as int].name == keys@[i as int].name@);
                assert(all@ =~= name@ + joined(sorts(keys@), i + 1));
            }
            i += 1;
        }
    }
    all
}

/// The name of the module's own that the `place`th key is grouped by. Where a key has
/// such a name, all the names of the keys follow it, so that it is none of them.
#[verus_spec(r =>
    requires
        long == has_such_name(sorts(keys@)),
    ensures
        r@ == g_name(place as nat) + name_end(sorts(keys@)),
)]
pub fn grouped_name(keys: &[Column], place: usize, long: bool) -> String {
    let mut name = own_name('g', place);
    proof_decl! { let ghost bare = name@; }
    proof! { assert(bare =~= g_name(place as nat)); }
    if long {
        let mut i = 0;
        proof! { assert(name@ =~= bare + joined(sorts(keys@), 0)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                name@ == bare + joined(sorts(keys@), i as int),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            name.push_str(&keys[i].name);
            proof! {
                assert(sorts(keys@)[i as int].name == keys@[i as int].name@);
                assert(name@ =~= bare + joined(sorts(keys@), i + 1));
            }
            i += 1;
        }
    }
    proof! { assert(name@ =~= bare + name_end(sorts(keys@))); }
    name
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A function of rows that no page names keeps its name, but where a key has such a
    /// name too.
    #[test]
    fn a_function_without_a_name_is_none_of_the_keys() {
        let key = |name: &str| Column::new(name.to_owned(), Holds::Text);
        let plain = [key("user")];
        assert!(!has_column_like(&plain));
        assert_eq!(counted_as(&plain, "$f0", false), "$f0");
        let odd = [key("user"), key("$F0")];
        assert!(has_column_like(&odd));
        assert_eq!(counted_as(&odd, "$f0", true), "$f0user$F0");
        assert_eq!(counted_as(&odd, "n", true), "n");
    }
}
