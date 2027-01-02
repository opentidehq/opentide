//! The values of a CSV text without quotes, as `parseCsv()` means them
//! ([`csv_read`]): the text split at the delimiter, each part with `trim` without the
//! spaces around it. That is what the lowering reads of such a text.
//!
//! The stage of `parseCsv()` is proved ([`super::csv_stage`]) with the term of a
//! column's value stated and not proved; the proof of that term takes these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::trimmed_end;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, split, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{csv_parts, csv_read, csv_value, other_than, run, space};

verus! {

/// A part of a text without quotes as its value: with `trim`, without the spaces
/// before and after it.
pub open spec fn bare_part(part: Text, trim: bool) -> Text {
    if trim {
        trimmed_end(part.skip(run(part, space()) as int), space())
    } else {
        part
    }
}

/// The parts that a text without quotes is split into, as their values.
pub open spec fn bare_parts(s: Text, delimiter: char, trim: bool) -> Seq<Text> {
    split(s, seq![delimiter]).map_values(|part: Text| bare_part(part, trim))
}

/// A run ends at the first character of another kind.
proof fn lemma_run(s: Text, of: spec_fn(char) -> bool)
    ensures
        run(s, of) <= s.len(),
        forall|i: int| 0 <= i < run(s, of) ==> of(#[trigger] s[i]),
        run(s, of) < s.len() ==> !of(s[run(s, of) as int]),
    decreases s.len(),
{
    if s.len() > 0 && of(s[0]) {
        lemma_run(s.skip(1), of);
        assert forall|i: int| 0 <= i < run(s, of) implies of(#[trigger] s[i]) by {
            if i > 0 {
                assert(s[i] == s.skip(1)[i - 1]);
            }
        }
    }
}

/// A run that ends inside the start of a text is the run of that start.
proof fn lemma_run_taken(s: Text, of: spec_fn(char) -> bool, k: nat)
    requires
        run(s, of) <= k <= s.len(),
    ensures
        run(s.take(k as int), of) == run(s, of),
    decreases k,
{
    if k > 0 && of(s[0]) {
        assert(s.take(k as int).skip(1) =~= s.skip(1).take(k - 1));
        lemma_run_taken(s.skip(1), of, (k - 1) as nat);
    }
}

/// The first delimiter of a text is where the run of other characters ends.
proof fn lemma_found_at(s: Text, delimiter: char, from: nat)
    requires
        from <= s.len(),
    ensures
        ({
            let end = from + run(s.skip(from as int), other_than(delimiter));
            find(s, seq![delimiter], from) == if end < s.len() {
                Some(end as nat)
            } else {
                None::<nat>
            }
        }),
    decreases s.len() - from,
{
    let rest = s.skip(from as int);
    let v = seq![delimiter];
    if from == s.len() {
        assert(!starts(rest, v));
        reveal_with_fuel(find, 2);
    } else {
        assert(rest.take(1) =~= seq![s[from as int]]);
        if s[from as int] == delimiter {
            assert(starts(rest, v));
        } else {
            assert(!starts(rest, v)) by {
                if starts(rest, v) {
                    assert(rest.take(1)[0] == v[0]);
                }
            }
            assert(rest.skip(1) =~= s.skip(from + 1 as int));
            lemma_found_at(s, delimiter, from + 1);
        }
    }
}

/// A text is split where the run of other characters ends.
pub(super) proof fn lemma_split_at(s: Text, delimiter: char)
    ensures
        ({
            let k = run(s, other_than(delimiter));
            split(s, seq![delimiter]) == if k < s.len() {
                seq![s.take(k as int)] + split(s.skip(k + 1 as int), seq![delimiter])
            } else {
                seq![s]
            }
        }),
{
    assert(s.skip(0) =~= s);
    lemma_found_at(s, delimiter, 0);
}

/// The first value of a text without quotes is its first part.
proof fn lemma_bare_value(s: Text, delimiter: char, trim: bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != '"',
        trim ==> delimiter != ' ',
    ensures
        ({
            let k = run(s, other_than(delimiter));
            csv_value(s, delimiter, trim) == Some(((bare_part(s.take(k as int), trim), false), k))
        }),
{
    let k = run(s, other_than(delimiter));
    let lead = if trim {
        run(s, space())
    } else {
        0
    };
    let t = s.skip(lead as int);
    lemma_run(s, other_than(delimiter));
    lemma_run(s, space());
    assert(lead <= k) by {
        if lead > k {
            assert(space()(s[k as int]));
        }
    }
    assert(!(t.len() > 0 && t[0] == '"')) by {
        if t.len() > 0 {
            assert(t[0] == s[lead as int]);
        }
    }
    let v = run(t, other_than(delimiter));
    lemma_run(t, other_than(delimiter));
    assert(lead + v == k) by {
        if lead + v < k {
            assert(t[v as int] == s[(lead + v) as int]);
            assert(other_than(delimiter)(s[(lead + v) as int]));
        } else if lead + v > k {
            assert(t[(k - lead) as int] == s[k as int]);
            assert(other_than(delimiter)(t[(k - lead) as int]));
        }
    }
    let part = s.take(k as int);
    assert(t.take(v as int) =~= part.skip(lead as int));
    if trim {
        lemma_run_taken(s, space(), k);
    } else {
        assert(part.skip(0) =~= part);
    }
}

/// `csv_read` of a text without quotes is the text split at the delimiter.
pub proof fn lemma_csv_bare(s: Text, delimiter: char, trim: bool, quoted: bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != '"',
        trim ==> delimiter != ' ',
    ensures
        csv_read(s, delimiter, trim) matches Some(read) && csv_parts(read, quoted) =~= bare_parts(
            s,
            delimiter,
            trim,
        ),
    decreases s.len(),
{
    let k = run(s, other_than(delimiter));
    lemma_run(s, other_than(delimiter));
    lemma_bare_value(s, delimiter, trim);
    lemma_split_at(s, delimiter);
    let first = (bare_part(s.take(k as int), trim), false);
    if k < s.len() {
        let rest = s.skip(k + 1 as int);
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] != '"' by {
            assert(rest[i] == s[k + 1 + i]);
        }
        lemma_csv_bare(rest, delimiter, trim, quoted);
        let others = csv_read(rest, delimiter, trim)->0;
        assert(csv_read(s, delimiter, trim) == Some(seq![first] + others));
        assert(csv_parts(seq![first] + others, quoted) =~= seq![first.0] + csv_parts(
            others,
            quoted,
        ));
        assert(bare_parts(s, delimiter, trim) =~= seq![first.0] + bare_parts(
            rest,
            delimiter,
            trim,
        ));
    } else {
        assert(s.take(k as int) =~= s);
        assert(csv_read(s, delimiter, trim) == Some(seq![first]));
        assert(csv_parts(seq![first], quoted) =~= seq![first.0]);
        assert(bare_parts(s, delimiter, trim) =~= seq![first.0]);
    }
}

} // verus!
