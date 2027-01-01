//! The names that a stage lists, where a `*` is any run of characters.
//!
//! What is proved: [`fits`] is the meaning's `fits_name`, [`listed`] its `listed_name`, and a
//! pattern on the names of a search is one on the columns of a module ([`lemma_on_columns`]),
//! where a name that begins with `$` has one more.
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::fits_name;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, own as is_own};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{internal, listed_name, starred};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::name_of;
use super::time::characters;

/// Whether a name is one that a pattern asks for.
#[verus_spec(r => ensures r == fits_name(pattern@, name@))]
pub(super) fn fits(pattern: &str, name: &str) -> bool {
    let (asks, of) = (characters(pattern), characters(name));
    // For each place of the name, whether what is left of the pattern fits what is left of it.
    let mut fit: Vec<bool> = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of@ == name@,
            j <= of@.len(),
            fit@.len() == j,
            forall|k: int| 0 <= k < j ==> !#[trigger] fit@[k],
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        fit.push(false);
        j += 1;
    }
    fit.push(true);
    let mut i = asks.len();
    proof! {
        assert(asks@.skip(i as int) =~= Seq::empty());
        assert forall|k: int| 0 <= k < fit@.len() implies #[trigger] fit@[k] == fits_name(asks@.skip(i as int), of@.skip(k)) by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            asks@ == pattern@,
            of@ == name@,
            i <= asks@.len(),
            fit@.len() == of@.len() + 1,
            forall|k: int| 0 <= k < fit@.len() ==> #[trigger] fit@[k] == fits_name(asks@.skip(i as int), of@.skip(k)),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        fit = fitted(&asks, &of, i, &fit);
    }
    proof! {
        assert(asks@.skip(0) =~= asks@);
        assert(of@.skip(0) =~= of@);
    }
    fit[0]
}

/// The same for one character of the pattern more.
#[verus_spec(r =>
    requires
        i < asks@.len(),
        fit@.len() == of@.len() + 1,
        forall|k: int| 0 <= k < fit@.len() ==> #[trigger] fit@[k] == fits_name(asks@.skip(i + 1), of@.skip(k)),
    ensures
        r@.len() == of@.len() + 1,
        forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] == fits_name(asks@.skip(i as int), of@.skip(k)),
)]
fn fitted(asks: &[char], of: &[char], i: usize, fit: &[bool]) -> Vec<bool> {
    let mut r: Vec<bool> = Vec::new();
    let star = asks[i] == '*';
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= fit@.len(),
            r@.len() == j,
            fit@.len() == of@.len() + 1,
        decreases fit@.len() - j,
    ))]
    while j < fit.len() {
        r.push(false);
        j += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < asks@.len(),
            star == (asks@[i as int] == '*'),
            j <= fit@.len(),
            r@.len() == fit@.len(),
            fit@.len() == of@.len() + 1,
            forall|k: int| 0 <= k < fit@.len() ==> #[trigger] fit@[k] == fits_name(asks@.skip(i + 1), of@.skip(k)),
            forall|k: int| j <= k < fit@.len() ==> #[trigger] r@[k] == fits_name(asks@.skip(i as int), of@.skip(k)),
        decreases j,
    ))]
    while j > 0 {
        j -= 1;
        let more = j < of.len();
        let one = if star {
            fit[j] || more && r[j + 1]
        } else {
            more && of[j] == asks[i] && fit[j + 1]
        };
        proof! {
            let (left, rest) = (asks@.skip(i as int), of@.skip(j as int));
            assert(left.skip(1) =~= asks@.skip(i + 1));
            assert(left[0] == asks@[i as int]);
            if more {
                assert(rest.skip(1) =~= of@.skip(j + 1));
                assert(rest[0] == of@[j as int]);
            }
            assert(one == fits_name(left, rest));
        }
        r[j] = one;
    }
    r
}

/// Whether a name is one of some names.
#[verus_spec(r => ensures r == listed_name(texts_of(names@), name@))]
pub(super) fn listed(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> !fits_name(#[trigger] texts_of(names@)[k], name@),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! { assert(texts_of(names@)[i as int] == names@[i as int]@); }
        if fits(&names[i], name) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name is among some names as it is.
#[verus_spec(r => ensures r == texts_of(names@).contains(name@))]
pub(super) fn has(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] texts_of(names@)[k] != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! { assert(texts_of(names@)[i as int] == names@[i as int]@); }
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name begins with `_`.
#[verus_spec(r => ensures r == internal(name@))]
pub(super) fn is_internal(name: &str) -> bool {
    let all = characters(name);
    !all.is_empty() && all[0] == '_'
}

/// The names that are written whole, or the patterns among them, as the columns of the module
/// that they ask for.
#[verus_spec(r =>
    ensures
        forall|c: Text| #[trigger] texts_of(r@).contains(c) <==> exists|i: int|
            0 <= i < names@.len() && starred(#[trigger] names@[i]@) == patterns && column_of(names@[i]@) == c,
)]
pub(super) fn columns_asked(names: &[String], patterns: bool) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|c: Text| #[trigger] texts_of(r@).contains(c) <==> exists|k: int|
                0 <= k < i && starred(#[trigger] names@[k]@) == patterns && column_of(names@[k]@) == c,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof_decl! { let ghost was = r@; }
        if super::assigned::has_char(&names[i], '*') == patterns {
            let column = super::table::own(&names[i]);
            if !has(&r, &column) {
                r.push(column);
            }
        }
        proof! {
            lemma_one_text(was, r@);
            assert forall|c: Text| #[trigger] texts_of(r@).contains(c) <==> exists|k: int|
                0 <= k < i + 1 && starred(#[trigger] names@[k]@) == patterns && column_of(names@[k]@) == c by {
                if texts_of(was).contains(c) {
                    let k = choose|k: int| 0 <= k < i && starred(#[trigger] names@[k]@) == patterns && column_of(names@[k]@) == c;
                    assert(0 <= k < i + 1);
                }
                assert(starred(names@[i as int]@) == names@[i as int]@.contains('*'));
            }
        }
        i += 1;
    }
    r
}

/// Some names with one more, where it is not there and does not begin with `_`.
// unproved(only what is known of the names for the commands that go through all of them): no proof
// reads it.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
pub(super) fn with_name(names: Box<[String]>, name: &str) -> Box<[String]> {
    let mut names = names.into_vec();
    if !name.starts_with('_') && !names.iter().any(|n| n == name) {
        names.push(name.to_owned());
    }
    names.into_boxed_slice()
}

/// Some names without one.
// unproved(only what is known of the names for the commands that go through all of them): no proof
// reads it.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
pub(super) fn without_name(names: Box<[String]>, name: &str) -> Box<[String]> {
    let mut names = names.into_vec();
    names.retain(|n| n != name);
    names.into_boxed_slice()
}

verus! {

/// A text more is among the texts.
pub proof fn lemma_one_text(was: Seq<String>, now: Seq<String>)
    ensures
        now.len() == was.len() + 1 && now.drop_last() =~= was ==> forall|c: Text| #[trigger]
            texts_of(now).contains(c) <==> texts_of(was).contains(c) || now.last()@ == c,
{
    if now.len() == was.len() + 1 && now.drop_last() =~= was {
        let (a, b) = (texts_of(was), texts_of(now));
        assert(b =~= a.push(now.last()@));
        assert forall|c: Text| #[trigger] b.contains(c) <==> a.contains(c) || now.last()@ == c by {
            if a.contains(c) {
                let i = choose|i: int| 0 <= i < a.len() && a[i] == c;
                assert(b[i] == c);
            }
            assert(b[b.len() - 1] == now.last()@);
            if b.contains(c) && now.last()@ != c {
                let i = choose|i: int| 0 <= i < b.len() && b[i] == c;
                assert(a[i] == c);
            }
        }
    }
}

/// A name that is written whole asks for itself alone.
pub proof fn lemma_whole_name(pattern: Text, name: Text)
    requires
        !starred(pattern),
    ensures
        fits_name(pattern, name) == (pattern == name),
    decreases pattern.len(),
{
    if pattern.len() > 0 {
        assert(pattern.contains(pattern[0]));
        if name.len() > 0 {
            let (p, n) = (pattern.skip(1), name.skip(1));
            assert(!starred(p)) by {
                if p.contains('*') {
                    let i = choose|i: int| 0 <= i < p.len() && p[i] == '*';
                    assert(pattern[i + 1] == '*');
                }
            }
            lemma_whole_name(p, n);
            if p == n && pattern[0] == name[0] {
                assert(pattern =~= seq![pattern[0]] + p);
                assert(name =~= seq![name[0]] + n);
            }
        }
    } else if name.len() == 0 {
        assert(pattern =~= name);
    }
}

/// Where no name has a `*`, a name is asked for where it is among them.
pub proof fn lemma_whole_names(names: Seq<Text>)
    requires
        !exists|i: int| 0 <= i < names.len() && starred(#[trigger] names[i]),
    ensures
        forall|name: Text| #[trigger] names.contains(name) <==> listed_name(names, name),
        forall|name: Text| #[trigger] names.to_set().contains(name) <==> listed_name(names, name),
{
    assert forall|name: Text| #[trigger] names.contains(name) <==> listed_name(names, name) by {
        if names.contains(name) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
            lemma_whole_name(names[i], name);
            assert(fits_name(names[i], name));
        }
        if listed_name(names, name) {
            let i = choose|i: int| 0 <= i < names.len() && fits_name(#[trigger] names[i], name);
            lemma_whole_name(names[i], name);
        }
    }
    assert forall|name: Text| #[trigger]
        names.to_set().contains(name) <==> listed_name(names, name) by {
        assert(names.to_set().contains(name) <==> names.contains(name));
    }
}

/// `*` asks for every name.
pub proof fn lemma_every_name(name: Text)
    ensures
        fits_name("*"@, name),
    decreases name.len(),
{
    reveal_strlit("*");
    reveal_with_fuel(fits_name, 2);
    assert("*"@.skip(1) =~= Seq::empty());
    if name.len() > 0 {
        lemma_every_name(name.skip(1));
    }
}

/// `_*` asks for the names that begin with `_`.
pub proof fn lemma_internal_names(name: Text)
    ensures
        fits_name("_*"@, name) == internal(name),
{
    reveal_strlit("_*");
    reveal_strlit("*");
    assert("_*"@.skip(1) =~= "*"@);
    if name.len() > 0 {
        lemma_every_name(name.skip(1));
    }
}

/// Whether a pattern on the names of a search is one on the columns of a module: no `$` stands
/// behind a `*` that begins it.
pub open spec fn on_columns(pattern: Text) -> bool {
    pattern.len() > 0 && (pattern[0] == '*' ==> !pattern.contains('$'))
}

/// A pattern without a `$` that begins with `*` does not see a `$` more.
proof fn lemma_one_more(pattern: Text, name: Text)
    requires
        pattern.len() > 0,
        pattern[0] == '*',
        !pattern.contains('$'),
        name.len() > 0,
        name[0] == '$',
    ensures
        fits_name(pattern, name) == fits_name(pattern, name.skip(1)),
    decreases pattern.len(),
{
    let p = pattern.skip(1);
    if p.len() > 0 {
        assert(pattern[1] == p[0]);
        assert(p[0] != '$');
        assert(!p.contains('$')) by {
            if p.contains('$') {
                let i = choose|i: int| 0 <= i < p.len() && p[i] == '$';
                assert(pattern[i + 1] == '$');
            }
        }
        if p[0] == '*' {
            lemma_one_more(p, name);
        }
        assert(!fits_name(p, name) || fits_name(p, name.skip(1)));
        reveal_with_fuel(fits_name, 2);
        assert(fits_name(p, name.skip(1)) ==> fits_name(pattern, name.skip(1)));
    }
    assert(fits_name(pattern, name) == (fits_name(p, name) || fits_name(pattern, name.skip(1))));
}

/// A pattern asks of a column what it asks of the name that the column has in the search.
pub proof fn lemma_on_columns(pattern: Text, name: Text)
    requires
        on_columns(pattern),
    ensures
        fits_name(column_of(pattern), column_of(name)) == fits_name(pattern, name),
{
    let (p, c) = (column_of(pattern), column_of(name));
    if name.len() > 0 && name[0] == '$' {
        assert(c.skip(1) =~= name && c[0] == '$');
        if pattern[0] == '$' {
            assert(p.skip(1) =~= pattern && p[0] == '$');
        } else if pattern[0] == '*' {
            assert(p == pattern);
            lemma_one_more(pattern, c);
        }
    } else {
        assert(c == name);
        if pattern[0] == '$' {
            assert(p.skip(1) =~= pattern && p[0] == '$');
            assert(!fits_name(pattern, name));
            assert(!fits_name(p, c));
        }
    }
}

/// A column that is not the module's own is the one of its name in the search.
pub proof fn lemma_named_back(c: Text)
    ensures
        !is_own(c) ==> column_of(name_of(c)) == c,
        name_of(column_of(c)) == c,
        !is_own(column_of(c)),
{
    super::cells::lemma_column_of(c, c);
    if c.len() > 0 && c[0] == '$' {
        assert(column_of(c).skip(1) =~= c);
        if !is_own(c) {
            assert(c.skip(1)[0] == '$');
            assert(column_of(c.skip(1)) =~= c);
        }
    }
}

} // verus!
