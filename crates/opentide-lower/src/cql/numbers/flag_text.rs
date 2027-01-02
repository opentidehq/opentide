//! `bitfield:extractFlagsAsString()` (functions-bitfield-extractflagsasstring): the names
//! of the set bits of a number as one text, the lowest bit first.
//!
//! What is proved: the call is worth what `bitfield_given` says of it, and what its box is
//! worth where the meaning says nothing, of a value whose bits are not read
//! (`held_number`). The names stand in a list, one test of a bit for each, and are joined.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{arg_written, each_once};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, call, present as kept};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, joined, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one, two_to};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, lemma_calls, made_call, per_text, together};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_function, says_term, terms_say};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Fraction;
use crate::words::Kind;

#[cfg(verus_keep_ghost)]
use super::super::DEPTH;
use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::{has_value, vendors_worth};
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::lemma_field_one;
#[cfg(verus_keep_ghost)]
use super::super::given::lemma_argument;
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{
    bit_set, bits_of, flag_pairs, name_of_bit, set_names, two_to_the,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{
    all_items, call_value, given as said_of, has_parameter, literal_or, named_as, takes,
    vendors_value,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    Asked, args_of, argument, field, field_of, is_array, items_of, literal, room,
};
#[cfg(verus_keep_ghost)]
use super::super::seen::{Place, one_string};
#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::flags_apart;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::spelled;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::held_number;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows;
#[cfg(verus_keep_ghost)]
use super::super::steps::as_flags;
use super::super::steps::{bit_number, given, items_in, text_written};
use super::super::texts::chosen_if;
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::held::{lemma_held, lemma_read, lemma_two_to, plussed, summed, texted};

verus! {

// ---- What the meaning says, of one value
/// The pairs of the flags that are read.
pub(in crate::cql) open spec fn as_pairs(flags: Seq<(u32, String)>) -> Seq<(int, Text)> {
    flags.map_values(|f: (u32, String)| (f.0 as int, f.1@))
}

/// What the call gives of a value, where `other` stands for one whose bits are not read.
#[verifier::opaque]
spec fn joined_of(names: Seq<(int, Text)>, separator: Text, v: Value, other: Value) -> Value {
    if as_text(v) is None {
        Value::Missing
    } else {
        match held_number(v) {
            Some(n) => Value::Str(joined(set_names(names, bits_of(n), 0), separator)),
            None => other,
        }
    }
}

/// A call that reads the flags of a field, these flags and this separator.
#[verifier::opaque]
spec fn reads_flags(call: Call, name: Text, names: Seq<(int, Text)>, separator: Text) -> bool {
    &&& call.name@ == "bitfield:extractFlagsAsString"@
    &&& !call.stray
    &&& !call.negated
    &&& takes(call.name@, args_of(call))
    &&& all_items(args_of(call), "flagNames"@).len() > 0
    &&& forall|q: Asked| #[trigger]
        field_of(q, args_of(call), "field"@) == Some(name) && flag_pairs(
            q,
            all_items(args_of(call), "flagNames"@),
        ) == Some(names) && literal_or(q, args_of(call), "separator"@, " "@) == Some(separator)
}

/// The meaning of such a call.
proof fn lemma_said(
    q: Asked,
    call: Call,
    depth: nat,
    name: Text,
    names: Seq<(int, Text)>,
    separator: Text,
)
    requires
        depth < DEPTH,
        reads_flags(call, name, names, separator),
        named_as(q, args_of(call)),
    ensures
        call_value(q, call, depth) == joined_of(
            names,
            separator,
            field(q, name),
            if as_text(field(q, name)) is None {
                Value::Missing
            } else {
                vendors_worth(call, depth)(q)
            },
        ),
{
    reveal(reads_flags);
    reveal(joined_of);
    letters!["if" "coalesce" "concat" "getField" "lower" "upper" "crypto:md5" "crypto:sha1"
        "crypto:sha256" "concatArray" "beta:param" "now" "start" "end" "array:length"
        "splitString" "format" "formatTime" "parseTimestamp" "length" "text:length" "replace"
        "urlDecode" "time:year" "time:month" "time:dayOfMonth" "time:hour" "time:minute"
        "time:second" "time:millisecond" "time:dayOfWeek" "time:dayOfYear" "time:weekOfYear"
        "time:dayOfWeekName" "time:monthName" "base64Decode" "parseHexString" "text:substring"
        "text:trim" "round" "parseInt" "duration" "subnet" "geohash" "geography:distance"
        "bitfield:extractFlagsAsString"];
    let of = call.name@;
    let args = args_of(call);
    assert(of.len() == 29 && of[0] == 'b');
    assert(field_of(q, args, "field"@) == Some(name));
    assert(said_of(q, of, args, depth) == super::super::meaning::numbers::bitfield_given(q, args));
}

/// The value of a call, of a module that says it where the meaning does and asks the box
/// elsewhere.
proof fn lemma_joined(
    of: Place,
    made: Term,
    call: Call,
    depth: nat,
    name: Text,
    names: Seq<(int, Text)>,
    separator: Text,
    boxed: Term,
)
    requires
        depth < DEPTH,
        reads_flags(call, name, names, separator),
        forall|q: Asked| #[trigger] named_as(q, args_of(call)),
        has_value(of, boxed, Ty::Any, vendors_worth(call, depth)),
        forall|q: Asked, w: World, s: Scope, v0: Value|
            #![trigger of.sees(q, w, s), worth(w, boxed, s, v0)]
            of.sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(
                w,
                made,
                s,
                joined_of(
                    names,
                    separator,
                    field(q, name),
                    if as_text(field(q, name)) is None {
                        Value::Missing
                    } else {
                        v0
                    },
                ),
            ),
    ensures
        has_value(of, made, Ty::Str, |q: Asked| call_value(q, call, depth)),
{
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies worth(
        w,
        made,
        s,
        call_value(q, call, depth),
    ) && one_string(call_value(q, call, depth)) by {
        let v0 = vendors_worth(call, depth)(q);
        assert(worth(w, boxed, s, v0) && one_string(v0));
        assert(named_as(q, args_of(call)));
        lemma_said(q, call, depth, name, names, separator);
        reveal(joined_of);
    }
}

// ---- The names of the set bits
/// The names of those of some flags whose bit is set, in the order they stand in.
spec fn shown(picked: Seq<(u32, Text)>, x: int) -> Seq<Text>
    decreases picked.len(),
{
    if picked.len() == 0 {
        Seq::empty()
    } else {
        shown(picked.drop_last(), x) + if rows::bit(x, picked.last().0 as nat) {
            seq![picked.last().1]
        } else {
            Seq::<Text>::empty()
        }
    }
}

/// What the test of one flag's bit gives.
spec fn item_of(picked: (u32, Text), x: int) -> Value {
    if rows::bit(x, picked.0 as nat) {
        Value::Str(picked.1)
    } else {
        Value::Missing
    }
}

proof fn lemma_two_same(k: nat)
    ensures
        two_to_the(k) == two_to(k),
    decreases k,
{
    if k > 0 {
        lemma_two_same((k - 1) as nat);
    }
}

proof fn lemma_two_split(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
        two_to(a) > 0,
    decreases a,
{
    if a > 0 {
        lemma_two_split((a - 1) as nat, b);
        assert(((a + b) - 1) as nat == (a - 1) as nat + b);
        assert(2 * (two_to((a - 1) as nat) * two_to(b)) == (2 * two_to((a - 1) as nat)) * two_to(b))
            by (nonlinear_arith);
    } else {
        assert(1 * two_to(b) == two_to(b));
    }
}

/// The bit that `rows` reads is the one that the meaning of the function reads.
proof fn lemma_bits(x: i64, b: nat)
    requires
        b < 64,
    ensures
        rows::bit(x as int, b) == bit_set(bits_of(x as int), b),
{
    lemma_two_same(b);
    lemma_two_split(b, 0);
    if x < 0 {
        let high = (64 - b) as nat;
        lemma_two_split(b, high);
        lemma_two_split(high, 0);
        lemma_two_to(64);
        vstd::arithmetic::power2::lemma2_to64();
        let t = two_to(b) as int;
        let m = two_to(high) as int;
        assert(t * m == 0x1_0000_0000_0000_0000);
        assert(m == 2 * two_to((high - 1) as nat));
        vstd::arithmetic::div_mod::lemma_hoist_over_denominator(x as int, m, t as nat);
        assert(m * t == t * m) by (nonlinear_arith);
        let low = x as int / t;
        assert((low + m) % 2 == low % 2) by {
            let half = two_to((high - 1) as nat) as int;
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(half, low, 2);
        }
        assert(bits_of(x as int) as int == x as int + 0x1_0000_0000_0000_0000);
    }
}

/// The name of a bit is that of the first flag that has it.
proof fn lemma_name_at(names: Seq<(int, Text)>, b: int, k: int)
    requires
        0 <= k <= names.len(),
        forall|i: int| 0 <= i < k ==> (#[trigger] names[i]).0 != b,
        k < names.len() ==> names[k].0 == b,
    ensures
        name_of_bit(names, b) == if k < names.len() {
            seq![names[k].1]
        } else {
            Seq::<Text>::empty()
        },
    decreases names.len(),
{
    if names.len() > 0 && k > 0 {
        assert(names[0].0 != b);
        let rest = names.skip(1);
        assert forall|i: int| 0 <= i < k - 1 implies (#[trigger] rest[i]).0 != b by {
            assert(rest[i] == names[i + 1]);
        }
        lemma_name_at(rest, b, k - 1);
    }
}

/// What the tests of the bits give, those without a value left out, is the names that show.
proof fn lemma_items_shown(picked: Seq<(u32, Text)>, x: int, items: Seq<Value>)
    requires
        items.len() == picked.len(),
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] == item_of(picked[i], x),
    ensures
        kept(items) == rows::texts_as_values(shown(picked, x)),
    decreases picked.len(),
{
    reveal(Seq::filter);
    if picked.len() > 0 {
        let rest = items.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == item_of(
            picked.drop_last()[i],
            x,
        ) by {
            assert(rest[i] == items[i]);
        }
        lemma_items_shown(picked.drop_last(), x, rest);
        let last = item_of(picked.last(), x);
        assert(items.last() == last);
        if rows::bit(x, picked.last().0 as nat) {
            let all = kept(rest).push(last);
            assert(kept(items) =~= all);
            assert(shown(picked, x) =~= shown(picked.drop_last(), x).push(picked.last().1));
        } else {
            assert(kept(items) =~= kept(rest));
            assert(shown(picked, x) =~= shown(picked.drop_last(), x));
        }
        assert(kept(items) =~= rows::texts_as_values(shown(picked, x)));
    } else {
        assert(kept(items) =~= rows::texts_as_values(shown(picked, x)));
    }
}

/// The texts of values that are texts are those.
proof fn lemma_texts(of: Seq<Text>)
    ensures
        all_texts(rows::texts_as_values(of)) == Some(of),
    decreases of.len(),
{
    let values = rows::texts_as_values(of);
    if of.len() > 0 {
        lemma_texts(of.drop_last());
        assert(values.drop_last() =~= rows::texts_as_values(of.drop_last()));
        assert(as_text(values.last()) == Some(of.last()));
        assert(of.drop_last().push(of.last()) =~= of);
    } else {
        assert(of =~= Seq::<Text>::empty());
    }
}

/// The names that the stage's meaning lists from a bit on.
spec fn listed_from(x: int, flags: Seq<(nat, Text)>, b: nat) -> Seq<Text> {
    Seq::new((64 - b) as nat, |i: int| b + i).filter(
        |i: int| rows::bit(x, i as nat) && rows::named(flags, i),
    ).map_values(
        |i: int| flags[choose|k: int| 0 <= k < flags.len() && (#[trigger] flags[k]).0 == i].1,
    )
}

/// Both ways to say the names of the set bits are one, of flags with one name for each bit.
pub(in crate::cql) proof fn lemma_one_listing(x: i64, flags: Seq<(u32, String)>)
    requires
        flags_apart(as_flags(flags)),
    ensures
        rows::set_flags(x as int, as_flags(flags)) == set_names(
            as_pairs(flags),
            bits_of(x as int),
            0,
        ),
{
    lemma_listing_from(x, flags, 0);
    assert(Seq::new(64, |i: int| 0nat + i) =~= Seq::new(64, |i: int| i));
}

proof fn lemma_listing_from(x: i64, flags: Seq<(u32, String)>, b: nat)
    requires
        b <= 64,
        flags_apart(as_flags(flags)),
    ensures
        listed_from(x as int, as_flags(flags), b) == set_names(
            as_pairs(flags),
            bits_of(x as int),
            b,
        ),
    decreases 64 - b,
{
    let of = as_flags(flags);
    let names = as_pairs(flags);
    let holds = |i: int| rows::bit(x as int, i as nat) && rows::named(of, i);
    let name = |i: int| of[choose|k: int| 0 <= k < of.len() && (#[trigger] of[k]).0 == i].1;
    let all = Seq::new((64 - b) as nat, |i: int| b + i);
    reveal(Seq::filter);
    if b == 64 {
        assert(all =~= Seq::<int>::empty());
        assert(listed_from(x as int, of, b) =~= Seq::<Text>::empty());
    } else {
        let rest = Seq::new((64 - (b + 1)) as nat, |i: int| (b + 1) + i);
        let here = seq![b as int];
        assert(all =~= here + rest);
        Seq::filter_distributes_over_add(here, rest, holds);
        lemma_listing_from(x, flags, b + 1);
        lemma_bits(x, b);
        assert(here.drop_last() =~= Seq::<int>::empty());
        assert(here.filter(holds) =~= if holds(b as int) {
            here
        } else {
            Seq::<int>::empty()
        });
        if rows::named(of, b as int) {
            let k = choose|k: int| 0 <= k < of.len() && (#[trigger] of[k]).0 == b as int;
            assert forall|i: int| 0 <= i < k implies (#[trigger] names[i]).0 != b by {
                assert(of[i].0 == flags[i].0);
                assert(of[k].0 == b);
            }
            assert(names[k].0 == b && names[k].1 == of[k].1);
            lemma_name_at(names, b as int, k);
            assert(name(b as int) == of[k].1);
        } else {
            assert forall|i: int| 0 <= i < names.len() implies (#[trigger] names[i]).0 != b by {
                assert(of[i].0 == flags[i].0);
            }
            lemma_name_at(names, b as int, names.len() as int);
        }
        let first = here.filter(holds).map_values(name);
        assert(first =~= if bit_set(bits_of(x as int), b) {
            name_of_bit(names, b as int)
        } else {
            Seq::<Text>::empty()
        });
        assert(listed_from(x as int, of, b) =~= first + listed_from(x as int, of, b + 1));
    }
}

/// What the bit `b` adds to the names that show: that of its flag, if it has one.
proof fn lemma_one_more(
    picked: Seq<(u32, Text)>,
    names: Seq<(int, Text)>,
    b: nat,
    name: Option<Text>,
    now: Seq<(u32, Text)>,
)
    requires
        b < 64,
        name_of_bit(names, b as int) == (match name {
            Some(t) => seq![t],
            None => Seq::<Text>::empty(),
        }),
        now == (match name {
            Some(t) => picked.push((b as u32, t)),
            None => picked,
        }),
        forall|x: i64| #[trigger]
            shown(picked, x as int) + set_names(names, bits_of(x as int), b) == set_names(
                names,
                bits_of(x as int),
                0,
            ),
    ensures
        forall|x: i64| #[trigger]
            shown(now, x as int) + set_names(names, bits_of(x as int), b + 1) == set_names(
                names,
                bits_of(x as int),
                0,
            ),
{
    assert forall|x: i64| #[trigger]
        shown(now, x as int) + set_names(names, bits_of(x as int), b + 1) == set_names(
            names,
            bits_of(x as int),
            0,
        ) by {
        let n = bits_of(x as int);
        let was = shown(picked, x as int);
        assert(was + set_names(names, n, b) == set_names(names, n, 0));
        lemma_bits(x, b);
        let here = if bit_set(n, b) {
            name_of_bit(names, b as int)
        } else {
            Seq::<Text>::empty()
        };
        assert(set_names(names, n, b) == here + set_names(names, n, b + 1));
        if name is Some {
            assert(now.drop_last() =~= picked);
        }
        assert(shown(now, x as int) =~= was + here);
        assert((was + here) + set_names(names, n, b + 1) =~= was + (here + set_names(
            names,
            n,
            b + 1,
        )));
    }
}

// ---- The arguments
/// Where no name is given twice, the items of a parameter are those of its one argument.
proof fn lemma_one_argument(args: Seq<(Text, Arg)>, name: Text)
    requires
        forall|i: int, j: int|
            0 <= i < j < args.len() ==> (#[trigger] args[i]).0 != (#[trigger] args[j]).0,
    ensures
        all_items(args, name) == (match argument(args, name) {
            Some(a) => items_of(a),
            None => Seq::<Arg>::empty(),
        }),
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.skip(1);
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[j]).0 by {
            assert(rest[i] == args[i + 1] && rest[j] == args[j + 1]);
        }
        lemma_one_argument(rest, name);
        if args[0].0 == name {
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).0 != name by {
                assert(rest[i] == args[i + 1]);
            }
            lemma_no_argument(rest, name);
            assert(all_items(args, name) =~= items_of(args[0].1));
        } else {
            assert(all_items(args, name) =~= all_items(rest, name));
        }
    }
}

proof fn lemma_no_argument(args: Seq<(Text, Arg)>, name: Text)
    requires
        forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).0 != name,
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.skip(1);
        assert(args[0].0 != name);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).0 != name by {
            assert(rest[i] == args[i + 1]);
        }
        lemma_no_argument(rest, name);
    }
}

/// A flag as the meaning reads it: `[bit, name]`.
spec fn pair_read(q: Asked, item: Arg, bit: int, name: Text) -> bool {
    &&& is_array(item)
    &&& items_of(item).len() == 2
    &&& literal(q, items_of(item)[0]) matches Some(t) && read_number(t) == Some(Value::Int(bit))
    &&& literal(q, items_of(item)[1]) == Some(name)
}

/// Flags that are read, each once, are what the meaning says is written.
proof fn lemma_pairs(q: Asked, of: Seq<Arg>, flags: Seq<(u32, String)>)
    requires
        flags.len() == of.len(),
        forall|i: int|
            #![trigger of[i]]
            0 <= i < of.len() ==> pair_read(q, of[i], flags[i].0 as int, flags[i].1@),
        forall|i: int| 0 <= i < flags.len() ==> (#[trigger] flags[i]).0 < 64,
        forall|i: int, j: int|
            #![trigger flags[i], flags[j]]
            0 <= i < j < flags.len() ==> flags[i].0 != flags[j].0 && flags[i].1@ != flags[j].1@,
    ensures
        flag_pairs(q, of) == Some(as_pairs(flags)),
{
    let pairs = of.map_values(
        |arg: Arg|
            {
                let items = items_of(arg);
                (
                    super::super::meaning::values::written_int(literal(q, items[0])),
                    literal(q, items[1]),
                )
            },
    );
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] pairs[i] == (
        Some(flags[i].0 as int),
        Some(flags[i].1@),
    ) && is_array(of[i]) && items_of(of[i]).len() == 2 by {
        assert(pair_read(q, of[i], flags[i].0 as int, flags[i].1@));
    }
    assert forall|i: int| 0 <= i < of.len() implies is_array(#[trigger] of[i]) && items_of(
        of[i],
    ).len() == 2 by {
        assert(pairs[i] == (Some(flags[i].0 as int), Some(flags[i].1@)));
    }
    assert forall|i: int| 0 <= i < pairs.len() implies ((#[trigger] pairs[i]).0 matches Some(bit)
        && 0 <= bit < 64) && pairs[i].1 is Some by {
        assert(flags[i].0 < 64);
    }
    assert forall|i: int, j: int| 0 <= i < j < pairs.len() implies (#[trigger] pairs[i]).0 != (
    #[trigger] pairs[j]).0 && pairs[i].1 != pairs[j].1 by {
        assert(flags[i].0 != flags[j].0 && flags[i].1@ != flags[j].1@);
        assert(pairs[i] == (Some(flags[i].0 as int), Some(flags[i].1@)));
        assert(pairs[j] == (Some(flags[j].0 as int), Some(flags[j].1@)));
    }
    assert(pairs.map_values(|p: (Option<int>, Option<Text>)| (p.0->0, p.1->0)) =~= as_pairs(flags));
}

/// The arguments of the function, each once, are those the meaning speaks of.
proof fn lemma_given(call: Call, names: Seq<&str>)
    requires
        call.name@ == "bitfield:extractFlagsAsString"@,
        names.len() == 4,
        names[0]@ == "field"@,
        names[1]@ == "flagNames"@,
        names[2]@ == "separator"@,
        names[3]@ == "as"@,
        each_once(call.args@, names),
    ensures
        takes(call.name@, args_of(call)),
        forall|i: int, j: int|
            0 <= i < j < args_of(call).len() ==> (#[trigger] args_of(call)[i]).0 != (
            #[trigger] args_of(call)[j]).0,
{
    letters!["if" "coalesce" "concat" "getField" "beta:param" "now" "start" "end"
        "array:length" "splitString" "format" "formatTime" "parseTimestamp" "base64Decode"
        "parseHexString" "text:substring" "text:trim" "round" "parseInt" "duration" "subnet"
        "geohash" "geography:distance" "concatArray" "bitfield:extractFlagsAsString" "field"
        "flagNames" "separator" "as"];
    let name = call.name@;
    let args = args_of(call);
    assert(name.len() == 29 && name[0] == 'b');
    assert forall|i: int, j: int| 0 <= i < j < args.len() implies (#[trigger] args[i]).0 != (
    #[trigger] args[j]).0 by {
        assert(args[i].0 == call.args@[i].0@ && args[j].0 == call.args@[j].0@);
    }
    assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i]).0 == "as"@
        || has_parameter(name, args[i].0) by {
        assert(args[i].0 == call.args@[i].0@);
    }
}

proof fn lemma_list_gives(e: Env, values: Seq<Value>)
    ensures
        comes_out(e, means::Function::List, values, Value::List(kept(values))),
{
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::List, values, false, inner) == Ok::<Value, Stop>(
            Value::List(kept(values)),
        ) by {
        reveal(call);
    }
}

} // verus!

/// A flag written `[bit, name]`: the bit as a number, the name as it is written.
#[verus_spec(r =>
    ensures
        r matches Some(flag) ==> flag.0 < 64 && forall|q: Asked| #[trigger]
            pair_read(q, *item, flag.0 as int, flag.1@),
)]
fn flag_of(item: &Arg) -> Option<(u32, String)> {
    let pair = items_in(item)?;
    if pair.len() != 2 {
        return None;
    }
    let number = text_written(&pair[0])?;
    let bit = bit_number(number.as_str())?;
    let name = text_written(&pair[1])?;
    if bit > 63 || name.is_empty() {
        return None;
    }
    proof! {
        lemma_read(number@);
        assert(fits(bit as int));
        assert forall|q: Asked| #[trigger] pair_read(q, *item, bit as int, name@) by {
            assert(literal(q, pair@[0]) == Some(number@));
            assert(literal(q, pair@[1]) == Some(name@));
        }
    }
    Some((bit, name.clone()))
}

/// The flags of `flagNames`, no two of one bit or one name.
#[verus_spec(r =>
    ensures
        r matches Some(flags) ==> flags@.len() > 0
            && items_of(*arg).len() == flags@.len()
            && forall|q: Asked| #[trigger] flag_pairs(q, items_of(*arg)) == Some(as_pairs(flags@)),
)]
fn flags_read(arg: &Arg) -> Option<Vec<(u32, String)>> {
    let items = items_in(arg)?;
    let mut flags: Vec<(u32, String)> = Vec::new();
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= items@.len(),
            flags@.len() == next,
            items_of(*arg) == items@,
            forall|i: int, q: Asked| #![trigger pair_read(q, items@[i], flags@[i].0 as int, flags@[i].1@)]
                0 <= i < next ==> pair_read(q, items@[i], flags@[i].0 as int, flags@[i].1@),
            forall|i: int| 0 <= i < next ==> (#[trigger] flags@[i]).0 < 64,
            forall|i: int, j: int| #![trigger flags@[i], flags@[j]]
                0 <= i < j < next ==> flags@[i].0 != flags@[j].0 && flags@[i].1@ != flags@[j].1@,
        decreases items@.len() - next,
    ))]
    while next < items.len() {
        let (bit, name) = flag_of(&items[next])?;
        let mut before = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                before <= next == flags@.len(),
                forall|i: int| 0 <= i < before ==> (#[trigger] flags@[i]).0 != bit && flags@[i].1@ != name@,
            decreases next - before,
        ))]
        while before < next {
            if flags[before].0 == bit || flags[before].1.as_str() == name.as_str() {
                return None;
            }
            before += 1;
        }
        flags.push((bit, name));
        next += 1;
    }
    if flags.is_empty() {
        return None;
    }
    proof! {
        assert forall|q: Asked| #[trigger] flag_pairs(q, items@) == Some(as_pairs(flags@)) by {
            assert forall|i: int| #![trigger items@[i]] 0 <= i < items@.len() implies pair_read(
                q,
                items@[i],
                flags@[i].0 as int,
                flags@[i].1@,
            ) by {}
            lemma_pairs(q, items@, flags@);
        }
    }
    Some(flags)
}

/// Where the first flag of a bit stands.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < flags@.len() && name_of_bit(as_pairs(flags@), bit as int) == seq![flags@[i as int].1@],
            None => name_of_bit(as_pairs(flags@), bit as int) == Seq::<Text>::empty(),
        },
)]
fn flag_at(flags: &[(u32, String)], bit: u32) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= flags@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] as_pairs(flags@)[k]).0 != bit,
        decreases flags@.len() - i,
    ))]
    while i < flags.len() {
        if flags[i].0 == bit {
            proof! { lemma_name_at(as_pairs(flags@), bit as int, i as int); }
            return Some(i);
        }
        i += 1;
    }
    proof! { lemma_name_at(as_pairs(flags@), bit as int, i as int); }
    None
}

impl Lowerer<'_> {
    /// The name of each flag, from the lowest bit on, where its bit of the number is set.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: i64|
                #![trigger worth(w, *number, s, Value::Int(x as int as _))]
                worth(w, *number, s, Value::Int(x as int as _)) ==> exists|items: Seq<Value>|
                    #![trigger kept(items)]
                    items.len() == r@.len() && kept(items) == rows::texts_as_values(
                        set_names(as_pairs(flags@), bits_of(x as int), 0),
                    ) && forall|i: int| 0 <= i < r@.len() ==> worth(w, #[trigger] r@[i], s, items[i]),
    )]
    fn named_bits(&self, number: &Term, flags: &[(u32, String)], at: ByteSpan) -> Vec<Term> {
        let mut parts: Vec<Term> = Vec::new();
        let mut bit = 0_u32;
        proof_decl! {
            let ghost names = as_pairs(flags@);
            let ghost mut picked = Seq::<(u32, Text)>::empty();
        }
        proof! {
            assert forall|x: i64| #[trigger]
                shown(picked, x as int) + set_names(names, bits_of(x as int), 0) == set_names(
                    names,
                    bits_of(x as int),
                    0,
                ) by {
                assert(shown(picked, x as int) =~= Seq::<Text>::empty());
                assert(shown(picked, x as int) + set_names(names, bits_of(x as int), 0) =~= set_names(names, bits_of(x as int), 0));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                bit <= 64,
                names == as_pairs(flags@),
                parts@.len() == picked.len(),
                forall|i: int| 0 <= i < picked.len() ==> (#[trigger] picked[i]).0 < 64,
                forall|w: World, s: Scope, x: i64, i: int|
                    #![trigger worth(w, *number, s, Value::Int(x as int as _)), parts@[i]]
                    worth(w, *number, s, Value::Int(x as int as _)) && 0 <= i < parts@.len()
                        ==> worth(w, parts@[i], s, item_of(picked[i], x as int)),
                forall|x: i64| #[trigger] shown(picked, x as int) + set_names(names, bits_of(x as int), bit as nat)
                    == set_names(names, bits_of(x as int), 0),
            decreases 64 - bit,
        ))]
        while bit < 64 {
            proof_decl! {
                let ghost mut name_found: Option<Text> = None;
                let ghost before = picked;
                let ghost parts_before = parts@;
            }
            if let Some(i) = flag_at(flags, bit) {
                let set = self.bit_is_set(number, bit, at);
                proof_decl! { let ghost is_set = set; }
                let name = term(&self.s, Term::text(flags[i].1.as_str()), at);
                proof_decl! { let ghost named_ = name; }
                let nothing = term(&self.s, Term::constant(Constant::Missing), at);
                proof_decl! { let ghost gone = nothing; }
                let item = term(&self.s, chosen_if(set, name, nothing), at);
                proof_decl! { let ghost made = item; }
                parts.push(item);
                proof! {
                    let text = flags@[i as int].1@;
                    name_found = Some(text);
                    picked = before.push((bit, text));
                    assert forall|w: World, s: Scope, x: i64|
                        #[trigger] worth(w, *number, s, Value::Int(x as int as _)) implies worth(w, made, s, item_of((bit, text), x as int)) by {
                        let set = rows::bit(x as int, bit as nat);
                        assert(true_when(w, is_set, s, set));
                        lemma_text_worth(w, named_, s, text);
                        lemma_constant_worth(w, Constant::Missing, gone, s);
                    }
                    assert forall|w: World, s: Scope, x: i64, k: int|
                        #![trigger worth(w, *number, s, Value::Int(x as int as _)), parts@[k]]
                        worth(w, *number, s, Value::Int(x as int as _)) && 0 <= k < parts@.len()
                        implies worth(w, parts@[k], s, item_of(picked[k], x as int)) by {
                        if k < parts_before.len() {
                            assert(parts@[k] == parts_before[k] && picked[k] == before[k]);
                        } else {
                            assert(parts@[k] == made && picked[k] == (bit, text));
                        }
                    }
                }
            }
            proof! { lemma_one_more(before, names, bit as nat, name_found, picked); }
            bit += 1;
        }
        proof! {
            assert forall|w: World, s: Scope, x: i64|
                #![trigger worth(w, *number, s, Value::Int(x as int as _))]
                worth(w, *number, s, Value::Int(x as int as _)) implies exists|items: Seq<Value>|
                    #![trigger kept(items)]
                    items.len() == parts@.len() && kept(items) == rows::texts_as_values(
                        set_names(names, bits_of(x as int), 0),
                    ) && forall|i: int| 0 <= i < parts@.len() ==> worth(w, #[trigger] parts@[i], s, items[i]) by {
                let items = Seq::new(picked.len(), |i: int| item_of(picked[i], x as int));
                lemma_items_shown(picked, x as int, items);
                assert(set_names(names, bits_of(x as int), 64) =~= Seq::<Text>::empty());
                assert(shown(picked, x as int) + set_names(names, bits_of(x as int), 64) == set_names(names, bits_of(x as int), 0));
                assert(shown(picked, x as int) =~= set_names(names, bits_of(x as int), 0));
                assert forall|i: int| 0 <= i < parts@.len() implies worth(w, #[trigger] parts@[i], s, items[i]) by {}
            }
        }
        parts
    }

    /// The names of the set flags as a list, from the lowest bit on.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: i64|
                #![trigger worth(w, *number, s, Value::Int(x as int as _))]
                worth(w, *number, s, Value::Int(x as int as _)) ==> worth(w, r, s, Value::List(
                    rows::texts_as_values(set_names(as_pairs(flags@), bits_of(x as int), 0)),
                )),
    )]
    pub(in crate::cql) fn names_of_bits(
        &self,
        number: &Term,
        flags: &[(u32, String)],
        at: ByteSpan,
    ) -> Term {
        let parts = self.named_bits(number, flags, at);
        proof_decl! { let ghost given = parts@; }
        let made = Term::call("list", parts);
        proof_decl! { let ghost bare = made; }
        let r = term(&self.s, made, at);
        proof! {
            letters!["list"];
            assert(made_call(r, means::Function::List, given)) by {
                lemma_calls("list"@, each(given));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && g == means::Function::List && terms_say(each(given), xs)) by {
                    assert(says_term(bare.formal(), x));
                    reveal(says_function);
                    reveal(opentide_semantics::form::function_form);
                }
            }
            assert forall|w: World, s: Scope, x: i64|
                #![trigger worth(w, *number, s, Value::Int(x as int as _))]
                worth(w, *number, s, Value::Int(x as int as _)) implies worth(w, r, s, Value::List(
                    rows::texts_as_values(set_names(as_pairs(flags@), bits_of(x as int), 0)),
                )) by {
                let items = choose|items: Seq<Value>|
                    #![trigger kept(items)]
                    items.len() == given.len() && kept(items) == rows::texts_as_values(
                        set_names(as_pairs(flags@), bits_of(x as int), 0),
                    ) && forall|i: int| 0 <= i < given.len() ==> worth(w, #[trigger] given[i], s, items[i]);
                lemma_list_gives(w.env, items);
                lemma_call_worth(w, r, means::Function::List, given, s, items, Value::List(kept(items)));
            }
        }
        r
    }

    /// The names of the set flags as a list where the value holds a number whose bits are
    /// read, and the box for any other.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one(v) == v && worth(w, boxed, s, v0) ==> worth(w, r, s, match held_number(v) {
                    Some(n) => Value::List(rows::texts_as_values(set_names(as_pairs(flags@), bits_of(n), 0))),
                    None => v0,
                }),
    )]
    pub(in crate::cql) fn listed_flags(
        &self,
        value: Term,
        boxed: Term,
        flags: &[(u32, String)],
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (of, else_) = (value, boxed); }
        let another = boxed.again();
        proof_decl! { let ghost others_too = another; }
        let (n, wholly, plus) = self.held(value, at);
        proof_decl! { let ghost (sum, is_int, is_plus) = (n, wholly, plus); }
        let list = self.names_of_bits(&n, flags, at);
        proof_decl! { let ghost listed_ = list; }
        let known = term(&self.s, chosen_if(wholly, list, another), at);
        proof_decl! { let ghost known_ = known; }
        let r = term(&self.s, chosen_if(plus, boxed, known), at);
        proof! {
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, of, s, v), worth(w, else_, s, v0)]
                worth(w, of, s, v) && one(v) == v && worth(w, else_, s, v0) implies worth(w, r, s, match held_number(v) {
                    Some(n) => Value::List(rows::texts_as_values(set_names(as_pairs(flags@), bits_of(n), 0))),
                    None => v0,
                }) by {
                lemma_held(v);
                assert(worth(w, others_too, s, v0));
                assert(worth(w, sum, s, summed(v)));
                assert(true_when(w, is_int, s, summed(v) is Int));
                assert(true_when(w, is_plus, s, plussed(v)));
                if summed(v) is Int {
                    let x = summed(v)->Int_0 as int as i64;
                    assert(worth(w, sum, s, Value::Int(x as int as _)));
                    let found = Value::List(rows::texts_as_values(set_names(as_pairs(flags@), bits_of(x as int), 0)));
                    assert(worth(w, listed_, s, found));
                    assert(worth(w, known_, s, found));
                } else {
                    assert(worth(w, known_, s, v0));
                }
            }
        }
        r
    }

    /// The names of the set flags as one text where the value holds a number, nothing
    /// where it has no text, and the box for any other.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one(v) == v && worth(w, boxed, s, v0) ==> worth(w, r, s, joined_of(
                    as_pairs(flags@),
                    separator@,
                    v,
                    if as_text(v) is None { Value::Missing } else { v0 },
                )),
    )]
    fn joined_flags(
        &self,
        value: Term,
        boxed: Term,
        flags: &[(u32, String)],
        separator: &str,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (of, else_) = (value, boxed); }
        let second = value.again();
        proof_decl! { let ghost asked = second; }
        let text = term(&self.s, as_a(second, Kind::Str, None), at);
        proof_decl! { let ghost texted_ = text; }
        let other = self.where_there(text, boxed, at);
        let another = other.again();
        proof_decl! { let ghost (others, others_too) = (other, another); }
        let (n, wholly, plus) = self.held(value, at);
        proof_decl! { let ghost (sum, is_int, is_plus) = (n, wholly, plus); }
        let list = self.names_of_bits(&n, flags, at);
        proof_decl! { let ghost listed_ = list; }
        let between = term(&self.s, Term::text(separator), at);
        proof_decl! { let ghost between_ = between; }
        let all = crate::called::join(list, between);
        proof_decl! { let ghost joined_ = all; }
        let all = term(&self.s, all, at);
        proof_decl! { let ghost all_ = all; }
        let known = term(&self.s, chosen_if(wholly, all, another), at);
        proof_decl! { let ghost known_ = known; }
        let r = term(&self.s, chosen_if(plus, other, known), at);
        proof! {
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, of, s, v), worth(w, else_, s, v0)]
                worth(w, of, s, v) && one(v) == v && worth(w, else_, s, v0) implies worth(w, r, s, joined_of(
                    as_pairs(flags@),
                    separator@,
                    v,
                    if as_text(v) is None { Value::Missing } else { v0 },
                )) by {
                reveal(joined_of);
                lemma_held(v);
                let u = texted(v);
                assert(cast(v, Kind::Str, None, Fraction::Cut) == u) by { reveal(cast); }
                assert(worth(w, asked, s, v));
                assert(worth(w, texted_, s, u));
                let o = if as_text(v) is None { Value::Missing } else { v0 };
                assert(worth(w, others, s, o));
                assert(worth(w, others_too, s, o));
                assert(worth(w, sum, s, summed(v)));
                assert(true_when(w, is_int, s, summed(v) is Int));
                assert(true_when(w, is_plus, s, plussed(v)));
                if summed(v) is Int {
                    let x = summed(v)->Int_0 as int as i64;
                    assert(worth(w, sum, s, Value::Int(x as int as _)));
                    let names = set_names(as_pairs(flags@), bits_of(x as int), 0);
                    let found = Value::List(rows::texts_as_values(names));
                    lemma_texts(names);
                    let by = Value::Str(separator@);
                    lemma_text_worth(w, between_, s, separator@);
                    let whole = per_text(by, |b: Text| together(listed(found), b));
                    assert(worth(w, joined_, s, whole));
                    assert(as_text(by) == Some(separator@));
                    assert(listed(found) == rows::texts_as_values(names));
                    assert(whole == Value::Str(joined(names, separator@)));
                    assert(worth(w, all_, s, whole));
                    assert(worth(w, known_, s, if plussed(v) { whole } else { whole }));
                } else {
                    assert(worth(w, known_, s, o));
                }
            }
        }
        r
    }

    /// `bitfield:extractFlagsAsString()`. `None` for a call that is not proved here.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            !call.stray,
            !call.negated,
            forall|q: Asked| #[trigger] named_as(q, args_of(*call)),
        ensures
            final(self).as_before(*old(self)),
            r matches Some(v) ==> has_value(old(self).place(*cols), v.0, v.1, |q: Asked| call_value(q, *call, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 5nat,
    )]
    pub(in crate::cql) fn flag_text(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let names = ["field", "flagNames", "separator", "as"];
        if call.name.as_str() != "bitfield:extractFlagsAsString" || !call.only(&names) {
            return None;
        }
        let arg = given(call, "flagNames")?;
        let flags = flags_read(arg)?;
        let separator = match given(call, "separator") {
            Some(s) => text_written(s)?.clone(),
            None => " ".to_owned(),
        };
        let Named::Field(name) = named(call, "field") else {
            return None;
        };
        proof! {
            let n = names@;
            assert(n[0]@ == "field"@ && n[1]@ == "flagNames"@ && n[2]@ == "separator"@ && n[3]@ == "as"@);
            lemma_given(*call, n);
            lemma_one_argument(args_of(*call), "flagNames"@);
            lemma_argument(call.args@, "separator"@);
            assert(reads_flags(*call, name@, as_pairs(flags@), separator@)) by {
                reveal(reads_flags);
                assert forall|q: Asked| #[trigger] literal_or(q, args_of(*call), "separator"@, " "@) == Some(separator@) by {
                    if let Some(a) = argument(args_of(*call), "separator"@) {
                        assert(spelled(a) == Some(separator@));
                    }
                }
            }
        }
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let value = self.read(&name, cols, written).0;
        proof_decl! { let ghost asked_of = value; }
        let boxed = self.boxed_worth(call, cols);
        proof_decl! { let ghost other = boxed; }
        let made = self.joined_flags(value, boxed, &flags, separator.as_str(), call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), worth(w, other, s, v0)]
                old(self).place(*cols).sees(q, w, s) && worth(w, other, s, v0) implies worth(
                    w,
                    made,
                    s,
                    joined_of(
                        as_pairs(flags@),
                        separator@,
                        field(q, name@),
                        if as_text(field(q, name@)) is None { Value::Missing } else { v0 },
                    ),
                ) by {
                lemma_field_one(q, name@);
                assert(worth(w, asked_of, s, field(q, name@)));
            }
            lemma_joined(old(self).place(*cols), made, *call, old(self).depth as nat, name@, as_pairs(flags@), separator@, other);
        }
        Some((made, Ty::Str))
    }
}
