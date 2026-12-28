//! What reads a value reads the same in its canonical form: names, numbers,
//! words, options, limits, and the lists of any of them.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::canonical::*;
#[cfg(verus_keep_ghost)]
use crate::form::*;
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json::value_of;
#[cfg(verus_keep_ghost)]
use crate::kept::*;
#[cfg(verus_keep_ghost)]
use crate::module::{Choice, Open};
use crate::module::{Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::still::lemma_plain_parts;
use crate::value::Text;
use crate::words::Word;

verus! {

/// A plain value whose canonical form nests at most so deep.
pub open spec fn fits_in(j: Json, deep: nat) -> bool {
    is_plain(j) && depth(canonical(j)) <= deep
}

/// Whether what one reader reads in a value the other reads in its canonical
/// form, as deep as that.
pub open spec fn carries<T>(
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
) -> bool {
    forall|v: Json|
        fits_in(v, deep) && (#[trigger] read(v)) is Some ==> again(canonical(v)) == read(v)
}

/// Whether the readers of one kind do so for plans, predicates and terms.
pub open spec fn agree(r: Readers, q: Readers, deep: nat) -> bool {
    &&& carries::<Plan>(r.plan, q.plan, deep)
    &&& carries::<Predicate>(r.predicate, q.predicate, deep)
    &&& carries::<Term>(r.term, q.term, deep)
    &&& forall|v: Json| fits_in(v, deep) && (#[trigger] (r.term)(v)) is Some ==> !is_whole_row(v)
}

/// Whether a value says that it is the whole row, which only an argument of a
/// box may.
pub open spec fn is_whole_row(j: Json) -> bool {
    get(j, "row"@) == Some(Json::Bool(true))
}

/// How deep the parts of a value's canonical form nest at most.
pub open spec fn below(j: Json) -> nat {
    (depth(canonical(j)) - 1) as nat
}

/// A value is a list, an object, or itself in its canonical form.
pub proof fn lemma_kind(j: Json)
    ensures
        j is List <==> canonical(j) is List,
        j is Object <==> canonical(j) is Object,
        !(j is List) && !(j is Object) ==> canonical(j) == j,
{
}

/// The values of a list are in the canonical one, each in its own.
pub proof fn lemma_items(j: Json, deep: nat)
    requires
        fits_in(j, deep),
        j is List,
    ensures
        canonical(j) == Json::List(canonical_items(j)),
        canonical_items(j).len() == (j->List_0).len(),
        forall|i: int|
            0 <= i < (j->List_0).len() ==> (#[trigger] canonical_items(j)[i]) == canonical(
                (j->List_0)[i],
            ),
        forall|i: int|
            0 <= i < (j->List_0).len() ==> fits_in(#[trigger] (j->List_0)[i], below(j)) && fits_in(
                (j->List_0)[i],
                deep,
            ),
{
    lemma_plain_parts(j);
    let of = j->List_0;
    let c = canonical(j);
    assert forall|i: int| 0 <= i < of.len() implies fits_in(#[trigger] of[i], below(j)) && fits_in(
        of[i],
        deep,
    ) by {
        lemma_deeper(c, of.len(), i);
        assert(canonical_items(j)[i] == canonical(of[i]));
    }
}

/// A list of what is alike is alike.
pub proof fn lemma_all<T>(
    j: Json,
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
)
    requires
        fits_in(j, deep),
        carries(read, again, deep),
        all_of(j, read) is Some,
    ensures
        all_of(canonical(j), again) == all_of(j, read),
{
    lemma_items(j, deep);
    let of = j->List_0;
    let all = canonical_items(j);
    assert forall|i: int| 0 <= i < all.len() implies again(#[trigger] all[i]) == read(of[i])
        && again(all[i]) is Some by {
        assert(read(of[i]) is Some);
    }
    assert(all_of(canonical(j), again)->0 =~= all_of(j, read)->0);
}

/// So are the lists that a reader of what is alike reads.
pub proof fn lemma_lists<T>(
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
)
    requires
        carries(read, again, deep),
    ensures
        forall|j: Json|
            #![trigger all_of(canonical(j), again)]
            fits_in(j, deep) && all_of(j, read) is Some ==> all_of(canonical(j), again) == all_of(
                j,
                read,
            ),
{
    assert forall|j: Json|
        #![trigger all_of(canonical(j), again)]
        fits_in(j, deep) && all_of(j, read) is Some implies all_of(canonical(j), again) == all_of(
        j,
        read,
    ) by {
        lemma_all(j, read, again, deep);
    }
}

/// A list of two things.
pub proof fn lemma_two<A, B>(
    j: Json,
    first: spec_fn(Json) -> Option<A>,
    first_again: spec_fn(Json) -> Option<A>,
    second: spec_fn(Json) -> Option<B>,
    second_again: spec_fn(Json) -> Option<B>,
    deep: nat,
)
    requires
        fits_in(j, deep),
        carries(first, first_again, deep),
        carries(second, second_again, deep),
        two(j, first, second) is Some,
    ensures
        two(canonical(j), first_again, second_again) == two(j, first, second),
{
    lemma_items(j, deep);
    let of = j->List_0;
    assert(canonical_items(j)[0] == canonical(of[0]));
    assert(canonical_items(j)[1] == canonical(of[1]));
    assert(first(of[0]) is Some && second(of[1]) is Some);
}

/// Something set, or open.
pub proof fn lemma_choice<T>(
    j: Json,
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
)
    requires
        fits_in(j, deep),
        carries(read, again, deep),
        choice(j, read) is Some,
    ensures
        choice(canonical(j), again) == choice(j, read),
{
    lemma_open_key(j);
    if has_key(j, "open"@) {
        lemma_open(j, read, again, deep);
    } else {
        assert(read(j) is Some);
    }
}

/// Whether a value is open stays.
pub proof fn lemma_open_key(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "open"@),
        has_key(canonical(j), "open"@) == has_key(j, "open"@),
{
    lemma_free_names();
    lemma_free(j, "open"@);
}

/// One of several.
pub proof fn lemma_open<T>(
    j: Json,
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
)
    requires
        fits_in(j, deep),
        carries(read, again, deep),
        open_form(j, read) is Some,
    ensures
        open_form(canonical(j), again) == open_form(j, read),
{
    lemma_free_names();
    lemma_free(j, "open"@);
    lemma_free(j, "id"@);
    lemma_only(j, seq!["open"@, "id"@, "reason"@, "example"@]);
    let of = get(j, "open"@)->0;
    lemma_kind(of);
    if of != Json::Str("any"@) {
        lemma_all(of, read, again, deep);
    }
}

/// A limit.
pub proof fn lemma_limit<T>(
    j: Json,
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
)
    requires
        fits_in(j, deep),
        carries(read, again, deep),
        limit(j, read) is Some,
    ensures
        limit(canonical(j), again) == limit(j, read),
{
    lemma_free_names();
    lemma_free(j, "from"@);
    lemma_free(j, "value"@);
    if has_key(j, "from"@) {
        lemma_exactly(j, seq!["value"@, "from"@]);
        let v = get(j, "value"@)->0;
        assert(read(v) is Some);
    } else {
        lemma_choice(j, read, again, deep);
    }
}

/// The keys that these read have no default.
proof fn lemma_free_names()
    ensures
        is_free("open"@),
        is_free("id"@),
        is_free("from"@),
        is_free("value"@),
{
    reveal(free_1);
    reveal(free_2);
    reveal(free_3);
    reveal(free_4);
    reveal(free_5);
    reveal(free_6);
    reveal(free_7);
    reveal(free_8);
}

/// Words, and options that are words.
pub proof fn lemma_words<T: Word>()
    ensures
        forall|v: Json|
            word_of::<T>(v) is Some ==> #[trigger] word_of::<T>(canonical(v)) == word_of::<T>(v),
        forall|v: Json|
            is_plain(v) && option::<T>(v) is Some ==> #[trigger] option::<T>(canonical(v))
                == option::<T>(v),
{
    assert forall|v: Json| word_of::<T>(v) is Some implies #[trigger] word_of::<T>(canonical(v))
        == word_of::<T>(v) by {
        lemma_kind(v);
    }
    assert forall|v: Json| is_plain(v) && option::<T>(v) is Some implies #[trigger] option::<T>(
        canonical(v),
    ) == option::<T>(v) by {
        let read = |v: Json| word_of::<T>(v);
        assert(carries(read, read, depth(canonical(v))));
        lemma_choice(v, read, read, depth(canonical(v)));
    }
}

/// The option that a word sets.
pub proof fn lemma_word<T: Word>(w: T, j: Json)
    requires
        !(j is List),
        !(j is Object),
        w.word() == value_of(j),
        forall|u: T| #[trigger] u.word() == w.word() ==> u == w,
    ensures
        word_of::<T>(j) == Some(w),
        option::<T>(j) == Some(Choice::Set(w)),
{
}

/// What nests nothing, or only limits and names.
pub proof fn lemma_simple()
    ensures
        forall|v: Json| a_name(v) is Some ==> #[trigger] a_name(canonical(v)) == a_name(v),
        forall|v: Json| a_text(v) is Some ==> #[trigger] a_text(canonical(v)) == a_text(v),
        forall|v: Json| set_by(v) is Some ==> #[trigger] set_by(canonical(v)) == set_by(v),
        forall|v: Json|
            whole_number(v) is Some ==> #[trigger] whole_number(canonical(v)) == whole_number(v),
        forall|v: Json| natural(v) is Some ==> #[trigger] natural(canonical(v)) == natural(v),
        forall|v: Json| a_number(v) is Some ==> #[trigger] a_number(canonical(v)) == a_number(v),
        forall|v: Json|
            a_duration(v) is Some ==> #[trigger] a_duration(canonical(v)) == a_duration(v),
        forall|v: Json|
            number_or_duration(v) is Some ==> #[trigger] number_or_duration(canonical(v))
                == number_or_duration(v),
        forall|v: Json| a_length(v) is Some ==> #[trigger] a_length(canonical(v)) == a_length(v),
        forall|v: Json|
            number_or_length(v) is Some ==> #[trigger] number_or_length(canonical(v))
                == number_or_length(v),
        forall|v: Json| flags(v) is Some ==> #[trigger] flags(canonical(v)) == flags(v),
        forall|v: Json| day(v) is Some ==> #[trigger] day(canonical(v)) == day(v),
        forall|v: Json|
            capture_group(v) is Some ==> #[trigger] capture_group(canonical(v)) == capture_group(v),
{
    reveal(a_duration);
    reveal(number_or_duration);
    reveal(a_length);
    reveal(number_or_length);
    reveal(day);
}

/// Limits.
pub proof fn lemma_limits()
    ensures
        forall|v: Json|
            is_plain(v) && count(v) is Some ==> #[trigger] count(canonical(v)) == count(v),
        forall|v: Json|
            is_plain(v) && lasting(v) is Some ==> #[trigger] lasting(canonical(v)) == lasting(v),
        forall|v: Json|
            is_plain(v) && amount(v) is Some ==> #[trigger] amount(canonical(v)) == amount(v),
        forall|v: Json|
            is_plain(v) && extent(v) is Some ==> #[trigger] extent(canonical(v)) == extent(v),
        forall|v: Json|
            is_plain(v) && name_option(v) is Some ==> #[trigger] name_option(canonical(v))
                == name_option(v),
{
    reveal(count);
    reveal(lasting);
    reveal(amount);
    reveal(extent);
    lemma_simple();
    let a = |v: Json| natural(v);
    let b = |v: Json| a_length(v);
    let c = |v: Json| number_or_duration(v);
    let d = |v: Json| a_name(v);
    let e = |v: Json| number_or_length(v);
    assert(forall|deep: nat| #[trigger] carries(a, a, deep));
    assert(forall|deep: nat| #[trigger] carries(b, b, deep));
    assert(forall|deep: nat| #[trigger] carries(c, c, deep));
    assert(forall|deep: nat| #[trigger] carries(d, d, deep));
    assert(forall|deep: nat| #[trigger] carries(e, e, deep));
    assert forall|v: Json| is_plain(v) && count(v) is Some implies #[trigger] count(canonical(v))
        == count(v) by {
        lemma_limit(v, a, a, depth(canonical(v)));
    }
    assert forall|v: Json| is_plain(v) && lasting(v) is Some implies #[trigger] lasting(
        canonical(v),
    ) == lasting(v) by {
        lemma_limit(v, b, b, depth(canonical(v)));
    }
    assert forall|v: Json| is_plain(v) && amount(v) is Some implies #[trigger] amount(canonical(v))
        == amount(v) by {
        lemma_limit(v, c, c, depth(canonical(v)));
    }
    assert forall|v: Json| is_plain(v) && extent(v) is Some implies #[trigger] extent(canonical(v))
        == extent(v) by {
        lemma_limit(v, e, e, depth(canonical(v)));
    }
    assert forall|v: Json| is_plain(v) && name_option(v) is Some implies #[trigger] name_option(
        canonical(v),
    ) == name_option(v) by {
        lemma_choice(v, d, d, depth(canonical(v)));
    }
}

/// An option that is any text.
pub proof fn lemma_text_option(v: Json)
    requires
        is_plain(v),
        text_option(v) is Some,
    ensures
        text_option(canonical(v)) == text_option(v),
{
    lemma_simple();
    let t = |v: Json| a_text(v);
    assert(forall|deep: nat| #[trigger] carries(t, t, deep));
    lemma_choice(v, t, t, depth(canonical(v)));
}

/// Lists of names, of pairs of names, and of days.
pub proof fn lemma_name_lists()
    ensures
        forall|v: Json|
            is_plain(v) && names(v) is Some ==> #[trigger] names(canonical(v)) == names(v),
        forall|v: Json|
            is_plain(v) && one_or_more_names(v) is Some ==> #[trigger] one_or_more_names(
                canonical(v),
            ) == one_or_more_names(v),
        forall|v: Json|
            is_plain(v) && two_names(v) is Some ==> #[trigger] two_names(canonical(v)) == two_names(
                v,
            ),
        forall|v: Json| is_plain(v) && days(v) is Some ==> #[trigger] days(canonical(v)) == days(v),
        forall|v: Json|
            is_plain(v) && reruns(v) is Some ==> #[trigger] reruns(canonical(v)) == reruns(v),
{
    lemma_simple();
    lemma_limits();
    let name = |v: Json| a_name(v);
    assert(forall|deep: nat| #[trigger] carries(name, name, deep));
    assert forall|v: Json| is_plain(v) && names(v) is Some implies #[trigger] names(canonical(v))
        == names(v) by {
        lemma_all(v, name, name, depth(canonical(v)));
    }
    assert forall|v: Json|
        is_plain(v) && one_or_more_names(v) is Some implies #[trigger] one_or_more_names(
        canonical(v),
    ) == one_or_more_names(v) by {
        lemma_kind(v);
        if a_name(v) is None {
            assert(names(canonical(v)) == names(v));
        }
    }
    assert forall|v: Json| is_plain(v) && two_names(v) is Some implies #[trigger] two_names(
        canonical(v),
    ) == two_names(v) by {
        lemma_pairs(v, name, name, depth(canonical(v)));
    }
    assert forall|v: Json| is_plain(v) && days(v) is Some implies #[trigger] days(canonical(v))
        == days(v) by {
        let read = |v: Json| day(v);
        assert(carries(read, read, depth(canonical(v))));
        lemma_all(v, read, read, depth(canonical(v)));
    }
    assert forall|v: Json| is_plain(v) && reruns(v) is Some implies #[trigger] reruns(canonical(v))
        == reruns(v) by {
        let read = |l: Json| lasting(l);
        assert(carries(read, read, depth(canonical(v))));
        lemma_all(v, read, read, depth(canonical(v)));
    }
}

/// A list of things with names.
pub proof fn lemma_pairs<T>(
    j: Json,
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
)
    requires
        fits_in(j, deep),
        carries(read, again, deep),
        pairs(j, read) is Some,
    ensures
        pairs(canonical(j), again) == pairs(j, read),
{
    lemma_simple();
    let name = |n: Json| a_name(n);
    assert(carries(name, name, deep));
    let one = |p: Json| two(p, |n: Json| a_name(n), read);
    let other = |p: Json| two(p, |n: Json| a_name(n), again);
    assert forall|p: Json| fits_in(p, deep) && (#[trigger] one(p)) is Some implies other(
        canonical(p),
    ) == one(p) by {
        lemma_two(p, name, name, read, again, deep);
    }
    lemma_all(j, one, other, deep);
}

/// `null`, or something.
pub proof fn lemma_or_null<T>(
    j: Json,
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
)
    requires
        fits_in(j, deep),
        carries(read, again, deep),
        or_null(j, read) is Some,
    ensures
        or_null(canonical(j), again) == or_null(j, read),
{
    lemma_kind(j);
    if !(j is Null) {
        assert(read(j) is Some);
    }
}

} // verus!
