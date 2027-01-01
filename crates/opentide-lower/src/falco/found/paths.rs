//! A path of `pmatch` as a regular expression: its components, each as a glob
//! or as it is, take the first components of the paths under it.
use opentide_semantics::pattern::alike;
use opentide_semantics::regular::{
    Bit, bit_text, cut as here, is_bit, is_row, row_text, take, takes as bit_takes,
};
use opentide_semantics::value::Text;
use opentide_semantics::words::Case;
use vstd::prelude::*;
use vstd::utf8::encode_utf8;

use crate::falco::fnmatch::{Part, components, finds, fnmatch, is_globbed, is_under, parts};
use crate::falco::globbed;
use crate::falco::meaning::is_root;
use crate::falco::pattern::{cut, lemma_split};

use super::bits::*;
use super::shapes::slashless;
use super::whole::{glob_bits, lemma_glob};
use super::written::{any_bit, lemma_any_take, lemma_any_text};

verus! {

/// `/` once or more, or with `false` any number of times.
pub open spec fn slashes(some: bool) -> Bit {
    Bit::Many(Box::new(Bit::Sign('/')), some)
}

/// What may stand behind the last component.
pub open spec fn below() -> Bit {
    Bit::Maybe(seq![Bit::Sign('/'), Bit::Many(Box::new(Bit::Any), false)])
}

/// A component of a path.
pub open spec fn comp_bits(of: Text) -> Seq<Bit> {
    if globbed::all_stars(of) {
        seq![Bit::Many(Box::new(any_bit(true)), true)]
    } else if is_globbed(of) {
        glob_bits(of, false, true)
    } else {
        signs(of)
    }
}

/// The components behind the first, and what may stand behind them.
pub open spec fn tail_bits(of: Seq<Text>) -> Seq<Bit>
    decreases of.len(),
{
    if of.len() == 0 {
        seq![below()]
    } else {
        seq![slashes(true)] + comp_bits(of[0]) + tail_bits(of.skip(1))
    }
}

pub open spec fn under_bits(p: Text) -> Seq<Bit> {
    let of = components(p);
    seq![slashes(false)] + comp_bits(of[0]) + tail_bits(of.skip(1))
}

/// Whether a component of a path is what one of a prefix asks for.
pub open spec fn fits(own: Text, there: Text) -> bool {
    if is_globbed(own) {
        fnmatch(own, there, false)
    } else {
        own == there
    }
}

pub open spec fn under(own: Seq<Text>, all: Seq<Text>) -> bool {
    &&& own.len() <= all.len()
    &&& forall|i: int| 0 <= i < own.len() ==> fits(#[trigger] own[i], all[i])
}

/// A component: not empty, and without a `/`.
pub open spec fn is_component(of: Text) -> bool {
    of.len() > 0 && slashless(of)
}

// The components of a text, from the front.
pub open spec fn are_all(of: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_component(#[trigger] of[i])
}

proof fn lemma_cons(first: Text, more: Seq<Text>)
    requires
        is_component(first),
        are_all(more),
    ensures
        are_all(seq![first] + more),
{
    let all = seq![first] + more;
    assert forall|i: int| 0 <= i < all.len() implies is_component(#[trigger] all[i]) by {
        if i > 0 {
            assert(all[i] == more[i - 1]);
        }
    }
}

proof fn lemma_cut_components(now: Text, p: Text)
    requires
        slashless(now),
    ensures
        are_all(cut(now, p)),
    decreases p.len(),
{
    let empty = Seq::<char>::empty();
    assert(slashless(empty));
    if p.len() == 0 {
        if now.len() > 0 {
            lemma_cons(now, Seq::empty());
            assert(cut(now, p) =~= seq![now] + Seq::<Text>::empty());
        } else {
            assert(cut(now, p) =~= Seq::<Text>::empty());
        }
    } else if p[0] != '/' {
        let more = now.push(p[0]);
        assert(slashless(more)) by {
            assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] != '/' by {
                if i < now.len() {
                    assert(more[i] == now[i]);
                }
            }
        }
        lemma_cut_components(more, p.skip(1));
        assert(cut(now, p) == cut(more, p.skip(1)));
    } else if now.len() > 0 {
        lemma_cut_components(empty, p.skip(1));
        lemma_cons(now, cut(empty, p.skip(1)));
        assert(cut(now, p) == seq![now] + cut(empty, p.skip(1)));
    } else {
        lemma_cut_components(now, p.skip(1));
        assert(cut(now, p) == cut(now, p.skip(1)));
    }
}

proof fn lemma_components(p: Text)
    ensures
        components(p) == cut(Seq::empty(), p),
        are_all(components(p)),
{
    let empty = Seq::<char>::empty();
    lemma_split(empty, p);
    assert(empty + p =~= p);
    assert(slashless(empty));
    lemma_cut_components(empty, p);
}

/// A path that is not the root has a component.
proof fn lemma_some(now: Text, p: Text, k: int)
    requires
        0 <= k < p.len(),
        p[k] != '/',
    ensures
        cut(now, p).len() > 0,
    decreases p.len(),
{
    if p[0] != '/' {
        lemma_grows(now.push(p[0]), p.skip(1));
    } else {
        assert(p.skip(1)[k - 1] == p[k]);
        lemma_some(Seq::empty(), p.skip(1), k - 1);
        lemma_some(now, p.skip(1), k - 1);
    }
}

proof fn lemma_grows(now: Text, p: Text)
    requires
        now.len() > 0,
    ensures
        cut(now, p).len() > 0,
    decreases p.len(),
{
    if p.len() > 0 && p[0] != '/' {
        lemma_grows(now.push(p[0]), p.skip(1));
    }
}

/// Where the first character that is no `/` is.
proof fn lemma_other(s: Text, i: int) -> (j: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= j <= s.len(),
        forall|k: int| i <= k < j ==> #[trigger] s[k] == '/',
        j < s.len() ==> s[j] != '/',
        cut(Seq::empty(), s.skip(i)) == cut(Seq::empty(), s.skip(j)),
    decreases s.len() - i,
{
    if i < s.len() && s[i] == '/' {
        assert(s.skip(i)[0] == '/');
        assert(s.skip(i).skip(1) =~= s.skip(i + 1));
        let j = lemma_other(s, i + 1);
        j
    } else {
        i
    }
}

/// Where the component from a place ends.
proof fn lemma_end(s: Text, i: int) -> (b: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= b <= s.len(),
        no_slash(s, i, b),
        b < s.len() ==> s[b] == '/',
    decreases s.len() - i,
{
    if i < s.len() && s[i] != '/' {
        let b = lemma_end(s, i + 1);
        b
    } else {
        i
    }
}

proof fn lemma_cut_to(now: Text, s: Text, i: int, b: int)
    requires
        0 <= i <= b <= s.len(),
        no_slash(s, i, b),
        b < s.len() ==> s[b] == '/',
        now.len() + (b - i) > 0,
    ensures
        cut(now, s.skip(i)) == seq![now + s.subrange(i, b)] + cut(Seq::empty(), s.skip(b)),
    decreases b - i,
{
    let p = s.skip(i);
    if i == b {
        assert(now + s.subrange(i, b) =~= now);
        if b == s.len() {
            assert(p =~= Seq::<char>::empty());
            assert(seq![now] + Seq::<Text>::empty() =~= seq![now]);
        } else {
            assert(p[0] == '/');
            assert(cut(Seq::empty(), p) == cut(Seq::empty(), p.skip(1)));
        }
    } else {
        assert(p[0] == s[i]);
        assert(p.skip(1) =~= s.skip(i + 1));
        let more = now.push(s[i]);
        lemma_cut_to(more, s, i + 1, b);
        assert(more + s.subrange(i + 1, b) =~= now + s.subrange(i, b));
    }
}

// The globs of one component.
proof fn lemma_stars(p: Text, t: Seq<u8>)
    requires
        globbed::all_stars(p),
        p.len() == 0 ==> t.len() == 0,
    ensures
        parts(p) matches Some(of) && finds(of, t, false),
    decreases p.len(),
{
    reveal_with_fuel(finds, 2);
    if p.len() > 0 {
        assert(p[0] == '*');
        let more = p.skip(1);
        assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] == '*' by {
            assert(more[i] == p[i + 1]);
        }
        let end = t.skip(t.len() as int);
        lemma_stars(more, end);
        let of = seq![Part::Run] + parts(more)->0;
        assert(of[0] == Part::Run);
        assert(of.skip(1) =~= parts(more)->0);
        assert(finds(of.skip(1), t.skip(t.len() as int), false));
    }
}

/// A component that is not stars alone takes no empty text.
proof fn lemma_not_empty(p: Text)
    requires
        !globbed::all_stars(p),
        parts(p) is Some,
    ensures
        !finds(parts(p)->0, Seq::empty(), false),
    decreases p.len(),
{
    let t = Seq::<u8>::empty();
    let of = parts(p)->0;
    assert(p.len() > 0);
    if p[0] == '*' {
        let more = p.skip(1);
        assert(!globbed::all_stars(more)) by {
            let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i] != '*';
            assert(more[i - 1] == p[i]);
        }
        let behind = parts(more)->0;
        lemma_not_empty(more);
        assert(of =~= seq![Part::Run] + behind);
        assert(of[0] == Part::Run);
        assert(of.skip(1) =~= behind);
        if finds(of, t, false) {
            let n = choose|n: int|
                0 <= n <= t.len() && finds(of.skip(1), #[trigger] t.skip(n), false);
            assert(t.skip(n) =~= t);
        }
    } else {
        assert(of.len() > 0 && !(of[0] is Run));
        if of[0] is Is {
            let c = of[0]->Is_0;
            vstd::utf8::encode_utf8_push(Seq::empty(), c);
            assert(Seq::<char>::empty().push(c) =~= seq![c]);
            opentide_spec::lemma_encode_scalar(c);
        }
    }
}

proof fn lemma_comp(of: Text, s: Text, a: int, b: int)
    requires
        is_component(of),
        globbed::component_text(of) is Some,
        0 <= a <= s.len(),
    ensures
        take(comp_bits(of), Case::Exact, s, a, b) == (a < b <= s.len() && no_slash(s, a, b) && fits(
            of,
            s.subrange(a, b),
        )),
{
    let case = Case::Exact;
    if take(comp_bits(of), case, s, a, b) {
        lemma_take_inside(comp_bits(of), case, s, a, b);
    }
    if globbed::all_stars(of) {
        let one = Bit::Many(Box::new(any_bit(true)), true);
        lemma_take_one(one, case, s, a, b);
        lemma_any_take(true, true, case, s, a, b);
        assert(of[0] == '*');
        assert(is_globbed(of));
        if a < b <= s.len() {
            lemma_stars(of, encode_utf8(s.subrange(a, b)));
        }
    } else if is_globbed(of) {
        lemma_glob(of, false, true, s);
        assert(crate::falco::meaning::case_of(false) == case);
        if a <= b <= s.len() {
            assert(take(glob_bits(of, false, true), case, s, a, b) == (fnmatch(
                of,
                s.subrange(a, b),
                false,
            ) && no_slash(s, a, b)));
            if a == b {
                assert(s.subrange(a, b) =~= Seq::<char>::empty());
                assert(encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
                if parts(of) is Some {
                    lemma_not_empty(of);
                }
            }
        }
    } else {
        lemma_signs_take(of, case, s, a, b);
        if a <= b <= s.len() {
            let seg = s.subrange(a, b);
            if b == a + of.len() && forall|k: int|
                0 <= k < of.len() ==> alike(case, #[trigger] of[k], s[a + k]) {
                assert forall|k: int| 0 <= k < of.len() implies #[trigger] of[k] == seg[k] by {
                    assert(alike(case, of[k], s[a + k]));
                }
                assert(of =~= seg);
                assert forall|k: int| a <= k < b implies #[trigger] s[k] != '/' by {
                    assert(of[k - a] == s[k]);
                }
            }
            if of == seg {
                assert forall|k: int| 0 <= k < of.len() implies alike(
                    case,
                    #[trigger] of[k],
                    s[a + k],
                ) by {
                    assert(seg[k] == s[a + k]);
                }
            }
        }
    }
}

// The whole.
proof fn lemma_slashes(some: bool, s: Text, a: int, b: int)
    ensures
        bit_takes(slashes(some), Case::Exact, s, a, b) == (0 <= a <= b <= s.len() && (some ==> a
            < b) && forall|k: int| a <= k < b ==> #[trigger] s[k] == '/'),
{
    reveal_with_fuel(bit_takes, 2);
    let one = Bit::Sign('/');
    assert forall|c: char| #[trigger]
        opentide_semantics::regular::has(one, Case::Exact, c) == (c == '/') by {}
    let every = forall|k: int|
        a <= k < b ==> opentide_semantics::regular::has(one, Case::Exact, #[trigger] s[k]);
    if every {
        assert forall|k: int| a <= k < b implies #[trigger] s[k] == '/' by {
            assert(opentide_semantics::regular::has(one, Case::Exact, s[k]));
        }
    }
    if forall|k: int| a <= k < b ==> #[trigger] s[k] == '/' {
        assert forall|k: int| a <= k < b implies opentide_semantics::regular::has(
            one,
            Case::Exact,
            #[trigger] s[k],
        ) by {}
    }
}

/// What may stand behind the last component, to the end.
proof fn lemma_below(s: Text, a: int)
    requires
        0 <= a <= s.len(),
    ensures
        take(seq![below()], Case::Exact, s, a, s.len() as int) == (a == s.len() || s[a] == '/'),
{
    let case = Case::Exact;
    let end = s.len() as int;
    let (first, any) = (Bit::Sign('/'), Bit::Many(Box::new(Bit::Any), false));
    let row = seq![first, any];
    lemma_take_one(below(), case, s, a, end);
    reveal_with_fuel(bit_takes, 2);
    assert(row =~= seq![first] + seq![any]);
    lemma_take_join(seq![first], seq![any], case, s, a, end);
    if a < end {
        lemma_take_one(first, case, s, a, a + 1);
        lemma_take_one(any, case, s, a + 1, end);
        assert(opentide_semantics::regular::has(first, case, s[a]) == (s[a] == '/'));
        assert forall|k: int| a + 1 <= k < end implies opentide_semantics::regular::has(
            Bit::Any,
            case,
            #[trigger] s[k],
        ) by {}
        if s[a] == '/' {
            assert(take(seq![first], case, s, a, a + 1));
            assert(take(seq![any], case, s, a + 1, end));
        }
    }
    if take(row, case, s, a, end) {
        let mid = choose|mid: int| #[trigger]
            take(seq![first], case, s, a, mid) && take(seq![any], case, s, mid, end);
        lemma_take_one(first, case, s, a, mid);
    }
}

pub open spec fn are_components(of: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> is_component(#[trigger] of[i]) && globbed::component_text(
            of[i],
        ) is Some
}

proof fn lemma_behind(of: Seq<Text>)
    requires
        of.len() > 0,
        are_components(of),
    ensures
        are_components(of.skip(1)),
        is_component(of[0]),
        globbed::component_text(of[0]) is Some,
{
    let more = of.skip(1);
    assert forall|i: int| 0 <= i < more.len() implies is_component(#[trigger] more[i])
        && globbed::component_text(more[i]) is Some by {
        assert(more[i] == of[i + 1]);
    }
}

/// A component and those behind it, from where a component starts.
proof fn lemma_from_component(own: Seq<Text>, s: Text, j: int)
    requires
        own.len() > 0,
        are_components(own),
        0 <= j <= s.len(),
        j < s.len() ==> s[j] != '/',
    ensures
        take(comp_bits(own[0]) + tail_bits(own.skip(1)), Case::Exact, s, j, s.len() as int)
            == under(own, cut(Seq::empty(), s.skip(j))),
    decreases own.len(), 0nat,
{
    let case = Case::Exact;
    let end = s.len() as int;
    let (c, more) = (own[0], own.skip(1));
    lemma_behind(own);
    let (first, behind) = (comp_bits(c), tail_bits(more));
    lemma_take_join(first, behind, case, s, j, end);
    let all = cut(Seq::empty(), s.skip(j));
    let b = lemma_end(s, j);
    if j == end {
        assert(s.skip(j) =~= Seq::<char>::empty());
        assert forall|m: int| !(#[trigger] take(first, case, s, j, m)) by {
            lemma_comp(c, s, j, m);
        }
    } else {
        if b == j {
            assert(false);
        }
        lemma_cut_to(Seq::empty(), s, j, b);
        let seg = s.subrange(j, b);
        assert(Seq::<char>::empty() + seg =~= seg);
        let rest = cut(Seq::empty(), s.skip(b));
        assert(all == seq![seg] + rest);
        lemma_from_end(more, s, b);
        lemma_comp(c, s, j, b);
        // The component ends where what stands behind it may start.
        assert forall|m: int| #[trigger]
            take(first, case, s, j, m) && take(behind, case, s, m, end) implies m == b by {
            lemma_comp(c, s, j, m);
            lemma_starts_slash(more, s, m);
            if m < b {
                assert(s[m] != '/');
            }
            if m > b {
                assert(s[b] != '/');
            }
        }
        assert(under(own, all) == (fits(c, seg) && under(more, rest))) by {
            if under(own, all) {
                assert(fits(own[0], all[0]));
                assert forall|i: int| 0 <= i < more.len() implies fits(
                    #[trigger] more[i],
                    rest[i],
                ) by {
                    assert(more[i] == own[i + 1]);
                    assert(fits(own[i + 1], all[i + 1]));
                }
            }
            if fits(c, seg) && under(more, rest) {
                assert forall|i: int| 0 <= i < own.len() implies fits(
                    #[trigger] own[i],
                    all[i],
                ) by {
                    if i > 0 {
                        assert(more[i - 1] == own[i]);
                        assert(fits(more[i - 1], rest[i - 1]));
                    }
                }
            }
        }
        if fits(c, seg) && under(more, rest) {
            assert(take(first, case, s, j, b));
            assert(take(behind, case, s, b, end));
        }
    }
}

/// What stands behind a component starts at a `/` or at the end.
proof fn lemma_starts_slash(of: Seq<Text>, s: Text, a: int)
    requires
        take(tail_bits(of), Case::Exact, s, a, s.len() as int),
    ensures
        0 <= a <= s.len(),
        a == s.len() || s[a] == '/',
{
    let case = Case::Exact;
    let end = s.len() as int;
    lemma_take_inside(tail_bits(of), case, s, a, end);
    if of.len() == 0 {
        lemma_below(s, a);
    } else {
        let first = seq![slashes(true)];
        let behind = comp_bits(of[0]) + tail_bits(of.skip(1));
        assert(tail_bits(of) =~= first + behind);
        lemma_take_join(first, behind, case, s, a, end);
        let mid = choose|mid: int| #[trigger]
            take(first, case, s, a, mid) && take(behind, case, s, mid, end);
        lemma_take_one(slashes(true), case, s, a, mid);
        lemma_slashes(true, s, a, mid);
        assert(s[a] == '/');
    }
}

/// The components behind, from where a component ends.
proof fn lemma_from_end(own: Seq<Text>, s: Text, i: int)
    requires
        are_components(own),
        0 <= i <= s.len(),
        i < s.len() ==> s[i] == '/',
    ensures
        take(tail_bits(own), Case::Exact, s, i, s.len() as int) == under(
            own,
            cut(Seq::empty(), s.skip(i)),
        ),
    decreases own.len(), 1nat,
{
    let case = Case::Exact;
    let end = s.len() as int;
    if own.len() == 0 {
        lemma_below(s, i);
    } else {
        let first = seq![slashes(true)];
        let behind = comp_bits(own[0]) + tail_bits(own.skip(1));
        assert(tail_bits(own) =~= first + behind);
        lemma_take_join(first, behind, case, s, i, end);
        let j = lemma_other(s, i);
        lemma_from_component(own, s, j);
        lemma_behind(own);
        assert forall|m: int| #[trigger]
            take(first, case, s, i, m) && take(behind, case, s, m, end) implies m == j by {
            lemma_take_one(slashes(true), case, s, i, m);
            lemma_slashes(true, s, i, m);
            lemma_not_slash(own, s, m);
            if m < j {
                assert(s[m] == '/');
            }
            if m > j {
                assert(s[j] == '/');
            }
        }
        if under(own, cut(Seq::empty(), s.skip(i))) {
            assert(take(behind, case, s, j, end));
            if j == end {
                lemma_not_slash(own, s, j);
            }
            lemma_take_one(slashes(true), case, s, i, j);
            lemma_slashes(true, s, i, j);
            assert(take(first, case, s, i, j));
        }
    }
}

/// A component starts at a character that is no `/`.
proof fn lemma_not_slash(own: Seq<Text>, s: Text, a: int)
    requires
        own.len() > 0,
        are_components(own),
        take(comp_bits(own[0]) + tail_bits(own.skip(1)), Case::Exact, s, a, s.len() as int),
    ensures
        0 <= a < s.len(),
        s[a] != '/',
{
    let case = Case::Exact;
    let end = s.len() as int;
    let (first, behind) = (comp_bits(own[0]), tail_bits(own.skip(1)));
    lemma_take_join(first, behind, case, s, a, end);
    let mid = choose|mid: int| #[trigger]
        take(first, case, s, a, mid) && take(behind, case, s, mid, end);
    lemma_take_inside(first, case, s, a, mid);
    lemma_behind(own);
    lemma_comp(own[0], s, a, mid);
}

// The text.
proof fn lemma_comp_text(of: Text)
    requires
        is_component(of),
        globbed::component_text(of) is Some,
    ensures
        globbed::component_text(of) == Some(row_text(comp_bits(of))),
        is_row(comp_bits(of)),
{
    if globbed::all_stars(of) {
        let one = Bit::Many(Box::new(any_bit(true)), true);
        lemma_any_text(true, true);
        lemma_row_one(one);
    } else if is_globbed(of) {
        lemma_glob(of, false, true, Seq::empty());
    } else {
        lemma_signs_text(of);
    }
}

proof fn lemma_marks_text()
    ensures
        bit_text(slashes(false)) == "/*"@,
        bit_text(slashes(true)) == "/+"@,
        bit_text(below()) == "(/.*)?"@,
        is_bit(slashes(false)),
        is_bit(slashes(true)),
        is_bit(below()),
{
    reveal_strlit("/*");
    reveal_strlit("/+");
    reveal_strlit("(/.*)?");
    reveal_with_fuel(bit_text, 3);
    reveal_with_fuel(is_bit, 3);
    let (first, any) = (Bit::Sign('/'), Bit::Many(Box::new(Bit::Any), false));
    let row = seq![first, any];
    assert(row =~= seq![first] + seq![any]);
    lemma_row_text_join(seq![first], seq![any]);
    lemma_row_one(first);
    lemma_row_one(any);
    assert(bit_text(slashes(false)) =~= "/*"@);
    assert(bit_text(slashes(true)) =~= "/+"@);
    assert(row_text(row) =~= seq!['/', '.', '*']);
    assert(bit_text(below()) =~= "(/.*)?"@);
}

/// The components behind others, as they are written, one more at the end.
proof fn lemma_join_text(of: Seq<Text>)
    requires
        of.len() > 0,
        forall|i: int| 0 <= i < of.len() ==> is_component(#[trigger] of[i]),
        globbed::components_text(of) is Some,
    ensures
        are_components(of),
        globbed::components_text(of)->0 + "(/.*)?"@ == row_text(
            comp_bits(of[0]) + tail_bits(of.skip(1)),
        ),
        is_row(comp_bits(of[0]) + tail_bits(of.skip(1))),
{
    lemma_written(of);
    lemma_tail_text(of.skip(1));
    lemma_behind(of);
    lemma_comp_text(of[0]);
    lemma_row_text_join(comp_bits(of[0]), tail_bits(of.skip(1)));
    lemma_front_text(of);
    assert(globbed::components_text(of)->0 + "(/.*)?"@ =~= row_text(comp_bits(of[0])) + row_text(
        tail_bits(of.skip(1)),
    ));
}

proof fn lemma_written(of: Seq<Text>)
    requires
        forall|i: int| 0 <= i < of.len() ==> is_component(#[trigger] of[i]),
        globbed::components_text(of) is Some,
    ensures
        are_components(of),
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies is_component(#[trigger] less[i]) by {
            assert(less[i] == of[i]);
        }
        lemma_written(less);
        assert forall|i: int| 0 <= i < of.len() implies is_component(#[trigger] of[i])
            && globbed::component_text(of[i]) is Some by {
            if i < less.len() {
                assert(less[i] == of[i]);
            }
        }
    }
}

/// [`globbed::components_text`] from the front.
pub open spec fn joined(of: Seq<Text>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        "/+"@ + globbed::component_text(of[0])->0 + joined(of.skip(1))
    }
}

proof fn lemma_joined_last(of: Seq<Text>)
    requires
        of.len() > 0,
    ensures
        joined(of) == joined(of.drop_last()) + "/+"@ + globbed::component_text(of.last())->0,
    decreases of.len(),
{
    let last = globbed::component_text(of.last())->0;
    if of.len() == 1 {
        assert(of.skip(1) =~= Seq::<Text>::empty());
        assert(of.drop_last() =~= Seq::<Text>::empty());
        assert(joined(of.skip(1)) =~= Seq::<char>::empty());
        assert(joined(of.drop_last()) =~= Seq::<char>::empty());
        assert(joined(of) =~= joined(of.drop_last()) + "/+"@ + last);
    } else {
        let more = of.skip(1);
        lemma_joined_last(more);
        assert(more.drop_last() =~= of.drop_last().skip(1));
        assert(of.drop_last()[0] == of[0]);
        assert(joined(of) =~= joined(of.drop_last()) + "/+"@ + last);
    }
}

proof fn lemma_front_text(of: Seq<Text>)
    requires
        of.len() > 0,
        are_components(of),
        globbed::components_text(of) is Some,
    ensures
        globbed::components_text(of)->0 == globbed::component_text(of[0])->0 + joined(of.skip(1)),
    decreases of.len(),
{
    if of.len() == 1 {
        assert(of.skip(1) =~= Seq::<Text>::empty());
        assert(joined(of.skip(1)) =~= Seq::<char>::empty());
        assert(of.drop_last() =~= Seq::<Text>::empty());
        assert(globbed::component_text(of[0])->0 + joined(of.skip(1)) =~= globbed::component_text(
            of[0],
        )->0);
    } else {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies is_component(#[trigger] less[i])
            && globbed::component_text(less[i]) is Some by {
            assert(less[i] == of[i]);
        }
        lemma_front_text(less);
        assert(less.skip(1) =~= of.skip(1).drop_last());
        assert(of.skip(1).last() == of.last());
        lemma_joined_last(of.skip(1));
        assert(less[0] == of[0]);
        assert(globbed::components_text(of)->0 =~= globbed::component_text(of[0])->0 + joined(
            of.skip(1),
        ));
    }
}

proof fn lemma_tail_text(of: Seq<Text>)
    requires
        are_components(of),
    ensures
        row_text(tail_bits(of)) == joined(of) + "(/.*)?"@,
        is_row(tail_bits(of)),
    decreases of.len(),
{
    lemma_marks_text();
    if of.len() == 0 {
        lemma_row_one(below());
        assert(joined(of) + "(/.*)?"@ =~= "(/.*)?"@);
    } else {
        lemma_behind(of);
        lemma_tail_text(of.skip(1));
        lemma_comp_text(of[0]);
        let (a, b, c) = (seq![slashes(true)], comp_bits(of[0]), tail_bits(of.skip(1)));
        lemma_row_one(slashes(true));
        lemma_row_text_join(a, b);
        lemma_row_text_join(a + b, c);
        assert(row_text(tail_bits(of)) =~= joined(of) + "(/.*)?"@);
    }
}

/// What is written for a path takes the paths under it.
pub proof fn lemma_under(p: Text, s: Text)
    requires
        !is_root(p),
        globbed::under_regex(p) is Some,
    ensures
        globbed::under_regex(p) == Some(row_text(under_bits(p))),
        is_row(under_bits(p)),
        take(under_bits(p), Case::Exact, s, 0, s.len() as int) == is_under(p, s),
{
    let case = Case::Exact;
    let end = s.len() as int;
    let own = components(p);
    lemma_components(p);
    lemma_components(s);
    assert(own.len() > 0) by {
        let k = choose|k: int| 0 <= k < p.len() && #[trigger] p[k] != '/';
        lemma_some(Seq::empty(), p, k);
    }
    // The text.
    lemma_join_text(own);
    lemma_marks_text();
    let lead = seq![slashes(false)];
    let behind = comp_bits(own[0]) + tail_bits(own.skip(1));
    assert(under_bits(p) =~= lead + behind);
    lemma_row_one(slashes(false));
    lemma_row_text_join(lead, behind);
    assert(globbed::under_regex(p)->0 =~= row_text(under_bits(p)));
    // What it takes.
    let all = components(s);
    assert(is_under(p, s) == under(own, all)) by {
        if is_under(p, s) {
            assert forall|i: int| 0 <= i < own.len() implies fits(#[trigger] own[i], all[i]) by {}
        }
        if under(own, all) {
            assert forall|i: int| 0 <= i < own.len() implies if is_globbed(#[trigger] own[i]) {
                fnmatch(own[i], all[i], false)
            } else {
                own[i] == all[i]
            } by {
                assert(fits(own[i], all[i]));
            }
        }
    }
    lemma_take_join(lead, behind, case, s, 0, end);
    assert(s.skip(0) =~= s);
    let j = lemma_other(s, 0);
    lemma_from_component(own, s, j);
    assert forall|m: int| #[trigger]
        take(lead, case, s, 0, m) && take(behind, case, s, m, end) implies m == j by {
        lemma_take_one(slashes(false), case, s, 0, m);
        lemma_slashes(false, s, 0, m);
        lemma_not_slash(own, s, m);
        if m < j {
            assert(s[m] == '/');
        }
        if m > j {
            assert(s[j] == '/');
        }
    }
    if under(own, all) {
        assert(take(behind, case, s, j, end));
        lemma_take_one(slashes(false), case, s, 0, j);
        lemma_slashes(false, s, 0, j);
        assert(take(lead, case, s, 0, j));
    }
}

} // verus!
