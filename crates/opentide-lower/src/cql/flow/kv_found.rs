//! `kvParse()`'s expression for a key finds the value that the meaning reads
//! ([`lemma_found`]): with the defaults, on a text that
//! [`super::super::stages::parsed::kv_read`] reads, the first
//! outcome of the whole tree holds the value of the key's last pair, and there is none where the key has no pair.
//!
//! The tree is this file's and its neighbours'. [`super::kv_text::lemma_reads`] says that
//! `opentide_semantics::perl::read_perl` reads the text of `kvParse()`'s expression into a
//! tree with these outcomes. The rest of `kvParse()` is not proved.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    How, Place, State, Tree, and_then, each, is_place, leads_here, outcomes, passes,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{kv_end, kv_key, kv_plain, kv_read, kv_value, other_space, run};
#[cfg(verus_keep_ghost)]
use super::kv_named::last_of;
#[cfg(verus_keep_ghost)]
use super::kv_part::{
    More, between, either, fits_more, in_word, is_sep, keys, lemma_pair, lemma_word, literal,
    pair_at, part, quoted_text, rest, sign, value_end, word_at,
};
#[cfg(verus_keep_ghost)]
use super::kv_regex::{
    Class, Classes, down, lemma_down_first, lemma_greedy, lemma_one, lemma_run, lemma_run_end,
    lemma_some, lemma_value, many, one, row, run_end, taken, value,
};
#[cfg(verus_keep_ghost)]
use super::kv_repeat::{body, dead, first, from, lemma_last, picked_at, place, tokens_of};

verus! {

/// A word or a pair of a text.
pub ghost struct Token {
    /// Where the word or the pair begins in the text.
    pub start: nat,
    /// The place behind the word, or behind the pair's value.
    pub end: nat,
    /// Where the key ends, of a pair.
    pub key_end: nat,
    /// Whether it is a pair, a key with `=` and a value; else it is a word.
    pub pair: bool,
}

/// The words and pairs of a text from a place on.
pub open spec fn tokens(s: Text, a: nat) -> Seq<Token>
    decreases
            if a < s.len() {
                s.len() - a
            } else {
                0
            },
{
    if a >= s.len() {
        Seq::empty()
    } else if is_sep(s[a as int]) {
        tokens(s, a + 1)
    } else {
        let w = a + run(s.skip(a as int), |c: char| in_word(c));
        if w < s.len() && s[w as int] == '=' {
            let end = value_end(s, w + 1);
            if a < end {
                seq![Token { start: a, end, key_end: w, pair: true }] + tokens(s, end)
            } else {
                Seq::empty()
            }
        } else if a < w {
            seq![Token { start: a, end: w, key_end: w, pair: false }] + tokens(s, w)
        } else {
            Seq::empty()
        }
    }
}

/// The value of a pair.
pub open spec fn value_of_pair(s: Text, t: Token) -> Text {
    (kv_value(s.skip(t.key_end + 1int), '=')->0).0
}

/// The keys and values of the pairs among some tokens.
pub open spec fn pairs_of(s: Text, t: Seq<Token>) -> Seq<(Text, Text)>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else if t[0].pair {
        seq![(s.subrange(t[0].start as int, t[0].key_end as int), value_of_pair(s, t[0]))]
            + pairs_of(s, t.skip(1))
    } else {
        pairs_of(s, t.skip(1))
    }
}

/// What a token is, and that no `=` stands two characters before it.
pub open spec fn good(s: Text, t: Token) -> bool {
    &&& if t.pair {
        pair_at(s, t.start, t.key_end, t.end)
    } else {
        word_at(s, t.start, t.end)
    }
    &&& t.start >= 2 ==> s[t.start - 2] != '='
}

/// Tokens apart by separators, up to the end of the text.
pub open spec fn chain(s: Text, sep: Class, t: Seq<Token>) -> bool {
    forall|i: int|
        0 <= i < t.len() ==> {
            let next = run_end(s, (#[trigger] t[i]).end, sep);
            if i + 1 < t.len() {
                t[i].end < next && t[i + 1].start == next
            } else {
                next == s.len()
            }
        }
}

/// A place between tokens, behind which no pair's `=` is left open.
pub open spec fn between_tokens(s: Text, a: nat) -> bool {
    &&& a <= s.len()
    &&& a >= 1 ==> s[a - 1] != '='
    &&& a >= 2 && is_sep(s[a - 1]) ==> s[a - 2] != '='
    &&& a == 0 || a == s.len() || is_sep(s[a - 1]) || is_sep(s[a as int])
}

/// Behind a word's start the meaning reads on as behind the word.
proof fn lemma_word_tail(r: Text, i: nat)
    requires
        0 < i <= run(r, |c: char| super::super::stages::parsed::kv_word(c, '=')),
        ({
            let w = run(r, |c: char| super::super::stages::parsed::kv_word(c, '='));
            w >= r.len() || r[w as int] == ' '
        }),
        r[0] != ' ',
    ensures
        kv_read(r, '=') == kv_read(r.skip(i as int), '='),
{
    let word = |c: char| super::super::stages::parsed::kv_word(c, '=');
    let w = run(r, word);
    lemma_run(r, word);
    assert(kv_read(r, '=') == kv_read(r.skip(w as int), '='));
    if i < w {
        let x = r.skip(i as int);
        lemma_run(x, word);
        assert(run(x, word) == w - i) by {
            let n = run(x, word);
            if n < w - i {
                assert(x[n as int] == r[n + i as int]);
                assert(word(r[n + i as int]));
            }
            if n > w - i {
                assert(word(x[w - i]));
                assert(x[w - i] == r[w as int]);
            }
        }
        assert(x[0] == r[i as int]);
        assert(word(r[i as int]));
        if w - i < x.len() {
            assert(x[w - i] == r[w as int]);
        }
        assert(x.skip(w - i) =~= r.skip(w as int));
        assert(kv_read(x, '=') == kv_read(x.skip(w - i), '='));
    }
}

/// A value that the meaning reads: where it ends, and what stands there.
proof fn lemma_value_end(s: Text, at: nat)
    requires
        at <= s.len(),
        kv_value(s.skip(at as int), '=') is Some,
    ensures
        ({
            let end = value_end(s, at);
            let used = (kv_value(s.skip(at as int), '=')->0).1;
            &&& at < end <= s.len()
            &&& used == end - at || (used == end - at + 1 && end < s.len() && s[end as int] == ','
                && (end + 1 < s.len() ==> s[end + 1int] == ' '))
            &&& end < s.len() ==> is_sep(s[end as int])
            &&& !is_sep(s[end - 1]) && s[end - 1] != '='
        }),
{
    let after = s.skip(at as int);
    let end = value_end(s, at);
    let len = (end - at) as nat;
    let used = (kv_value(after, '=')->0).1;
    if after.len() > 0 && (after[0] == '"' || after[0] == '\'') {
        let q = after[0];
        let inside = |c: char| c != q && c != '\\';
        lemma_run(after.skip(1), inside);
    } else {
        let bare = |c: char| super::super::stages::parsed::kv_bare(c, '=');
        lemma_run(after, bare);
    }
    assert(kv_end(after, len) == Some(used));
    assert(0 < len <= after.len());
    if end < s.len() {
        assert(s[end as int] == after[len as int]);
    }
    if end + 1 < s.len() {
        assert(s[end + 1int] == after[len + 1int]);
    }
    assert(s[end - 1] == after[len - 1]);
}

/// Behind a value's `,` the meaning reads on as at it.
proof fn lemma_comma(s: Text, end: nat)
    requires
        end < s.len(),
        s[end as int] == ',',
        end + 1 < s.len() ==> s[end + 1int] == ' ',
    ensures
        kv_read(s.skip(end as int), '=') == kv_read(s.skip(end + 1int), '='),
{
    let word = |c: char| super::super::stages::parsed::kv_word(c, '=');
    let comma = s.skip(end as int);
    assert(comma[0] == ',');
    lemma_run(comma, word);
    assert(word(comma[0]));
    if comma.len() > 1 {
        assert(comma[1] == s[end + 1int]);
    }
    assert(run(comma, word) == 1) by {
        if run(comma, word) > 1 {
            assert(word(comma[1]));
        }
    }
    assert(comma.skip(1) =~= s.skip(end + 1int));
}

/// How the meaning reads a text whose first word has a `=` behind it.
proof fn lemma_read_pair(r: Text)
    requires
        kv_read(r, '=') is Some,
        r.len() > 0,
        r[0] != ' ',
        run(r, |c: char| in_word(c)) < r.len(),
        r[run(r, |c: char| in_word(c)) as int] == '=',
    ensures
        ({
            let n = run(r, |c: char| in_word(c));
            let after = r.skip(n + 1int);
            let given = kv_value(after, '=')->0;
            &&& n > 0
            &&& forall|i: int| 0 <= i < n ==> kv_key(#[trigger] r.take(n as int)[i])
            &&& kv_value(after, '=') is Some
            &&& kv_read(after.skip(given.1 as int), '=') is Some
            &&& kv_read(r, '=') == Some(
                seq![(r.take(n as int), given.0)] + kv_read(after.skip(given.1 as int), '=')->0,
            )
        }),
{
    let word = |c: char| super::super::stages::parsed::kv_word(c, '=');
    let inner = |c: char| in_word(c);
    lemma_run(r, inner);
    lemma_run(r, word);
    let n = run(r, inner);
    let n2 = run(r, word);
    assert(n <= n2) by {
        if n2 < n {
            assert(inner(r[n2 as int]));
            assert(!word(r[n2 as int]));
        }
    }
    assert(n2 == n) by {
        if n2 > n {
            assert(word(r[n as int]));
        }
    }
}

/// The pair that stands at a place, and what follows it.
proof fn lemma_pair_step(k: Classes, m: More, s: Text, a: nat, pairs: Seq<(Text, Text)>) -> (out: (
    nat,
    Seq<(Text, Text)>,
    Token,
))
    requires
        fits_more(k, m),
        kv_plain(s),
        between_tokens(s, a),
        a < s.len(),
        !is_sep(s[a as int]),
        kv_read(s.skip(a as int), '=') == Some(pairs),
        a + run(s.skip(a as int), |c: char| in_word(c)) < s.len(),
        s[(a + run(s.skip(a as int), |c: char| in_word(c))) as int] == '=',
    ensures
        ({
            let (end, more, head) = out;
            let w = a + run(s.skip(a as int), |c: char| in_word(c));
            &&& end == value_end(s, w + 1)
            &&& a < end <= s.len()
            &&& head == (Token { start: a, end, key_end: w as nat, pair: true })
            &&& good(s, head)
            &&& between_tokens(s, end)
            &&& kv_read(s.skip(end as int), '=') == Some(more)
            &&& run_end(s, a, k.ends) == a
            &&& end < s.len() ==> end < run_end(s, end, k.ends)
            &&& end == s.len() ==> run_end(s, end, k.ends) == s.len()
            &&& pairs == seq![(s.subrange(a as int, w as int), value_of_pair(s, head))] + more
        }),
{
    hide(kv_read);
    hide(kv_value);
    let inner = |c: char| in_word(c);
    let r = s.skip(a as int);
    let n = run(r, inner);
    let w = a + n;
    assert forall|i: int| 0 <= i < s.len() implies !other_space(#[trigger] s[i]) by {}
    lemma_read_pair(r);
    assert(r[0] == s[a as int]);
    assert(run_end(s, a, k.ends) == a) by {
        assert(!taken(k.ends, s[a as int]));
    }
    let key = r.take(n as int);
    assert(key =~= s.subrange(a as int, w as int));
    let after = r.skip(n + 1int);
    assert(after =~= s.skip(w + 1int));
    assert(r[n as int] == s[w as int]);
    let v = (kv_value(after, '=')->0).0;
    let used = (kv_value(after, '=')->0).1;
    let more = kv_read(after.skip(used as int), '=')->0;
    let end = value_end(s, w + 1);
    lemma_value_end(s, (w + 1) as nat);
    assert(pair_at(s, a, w as nat, end)) by {
        assert forall|i: int| a <= i < w implies kv_key(#[trigger] s[i]) by {
            assert(s[i] == key[i - a]);
        }
    }
    if used == end - (w + 1) {
        assert(after.skip(used as int) =~= s.skip(end as int));
    } else {
        lemma_comma(s, end);
        assert(after.skip(used as int) =~= s.skip(end + 1int));
    }
    assert(between_tokens(s, end));
    let head = Token { start: a, end, key_end: w as nat, pair: true };
    assert(good(s, head));
    assert(value_of_pair(s, head) == v);
    if end < s.len() {
        assert(taken(k.ends, s[end as int]));
        lemma_run_end(s, end + 1, k.ends);
    }
    (end, more, head)
}

/// The word that stands at a place, and what follows it.
proof fn lemma_word_step(k: Classes, m: More, s: Text, a: nat, pairs: Seq<(Text, Text)>) -> (head:
    Token)
    requires
        fits_more(k, m),
        kv_plain(s),
        between_tokens(s, a),
        a < s.len(),
        !is_sep(s[a as int]),
        kv_read(s.skip(a as int), '=') == Some(pairs),
        !(a + run(s.skip(a as int), |c: char| in_word(c)) < s.len() && s[(a + run(
            s.skip(a as int),
            |c: char| in_word(c),
        )) as int] == '='),
    ensures
        ({
            let w = a + run(s.skip(a as int), |c: char| in_word(c));
            &&& a < w <= s.len()
            &&& head == (Token { start: a, end: w as nat, key_end: w as nat, pair: false })
            &&& good(s, head)
            &&& between_tokens(s, w as nat)
            &&& kv_read(s.skip(w as int), '=') == Some(pairs)
            &&& run_end(s, a, k.ends) == a
            &&& w < s.len() ==> w < run_end(s, w as nat, k.ends)
            &&& w == s.len() ==> run_end(s, w as nat, k.ends) == s.len()
        }),
{
    let word = |c: char| super::super::stages::parsed::kv_word(c, '=');
    let inner = |c: char| in_word(c);
    let r = s.skip(a as int);
    assert forall|i: int| 0 <= i < s.len() implies !other_space(#[trigger] s[i]) by {}
    lemma_run(r, inner);
    lemma_run(r, word);
    let n = run(r, inner);
    let n2 = run(r, word);
    let w = a + n;
    assert(n <= n2) by {
        if n2 < n {
            assert(inner(r[n2 as int]));
            assert(!word(r[n2 as int]));
        }
    }
    assert(r[0] == s[a as int]);
    if w < s.len() {
        assert(r[n as int] == s[w as int]);
    }
    assert(run_end(s, a, k.ends) == a) by {
        assert(!taken(k.ends, s[a as int]));
    }
    if n == 0 {
        assert(!word(r[0]) || r[0] == ',' || r[0] == ' ');
        assert(n2 == 0) by {
            if n2 > 0 {
                assert(word(r[0]));
                assert(!inner(r[0]));
            }
        }
    }
    assert(n > 0);
    if w < s.len() && !is_sep(s[w as int]) {
        assert(!inner(r[n as int]));
        assert(n2 == n) by {
            if n2 > n {
                assert(word(r[n as int]));
            }
        }
    }
    assert(w >= s.len() || is_sep(s[w as int]));
    if n2 < r.len() && r[n2 as int] == '=' {
        assert(n2 > n) by {
            if n2 == n {
                assert(r[n as int] == s[w as int]);
            }
        }
        assert(r[n as int] == ',');
        assert(!kv_key(r.take(n2 as int)[n as int]));
    }
    assert(n2 >= r.len() || r[n2 as int] == ' ');
    lemma_word_tail(r, n);
    assert(r.skip(n as int) =~= s.skip(w as int));
    assert(!(w + 1 < s.len() && s[w as int] == ' ' && s[w + 1int] == '=')) by {
        if w + 1 < s.len() && s[w as int] == ' ' && s[w + 1int] == '=' {
            let x = s.skip(w as int);
            assert(x[0] == ' ');
            assert(x.skip(1) =~= s.skip(w + 1int));
            let y = s.skip(w + 1int);
            assert(y[0] == '=');
            assert(run(y, word) == 0);
            assert(kv_read(y, '=') is None);
        }
    }
    assert(word_at(s, a, w as nat)) by {
        assert forall|i: int| a <= i < w implies in_word(#[trigger] s[i]) by {
            assert(s[i] == r[i - a]);
            assert(inner(r[i - a]));
        }
    }
    assert(s[w - 1] == r[n - 1]);
    assert(inner(r[n - 1]));
    assert(between_tokens(s, w as nat));
    if w < s.len() {
        assert(taken(k.ends, s[w as int]));
        lemma_run_end(s, (w + 1) as nat, k.ends);
    }
    Token { start: a, end: w as nat, key_end: w as nat, pair: false }
}

/// What the tokens of a text are that the meaning reads.
pub(super) proof fn lemma_tokens(k: Classes, m: More, s: Text, a: nat, pairs: Seq<(Text, Text)>)
    requires
        fits_more(k, m),
        kv_plain(s),
        between_tokens(s, a),
        kv_read(s.skip(a as int), '=') == Some(pairs),
    ensures
        ({
            let t = tokens(s, a);
            let next = run_end(s, a, k.ends);
            &&& forall|i: int| 0 <= i < t.len() ==> good(s, #[trigger] t[i])
            &&& chain(s, k.ends, t)
            &&& t.len() == 0 ==> next == s.len()
            &&& t.len() > 0 ==> t[0].start == next
            &&& pairs_of(s, t) == pairs
        }),
    decreases s.len() - a,
{
    let word = |c: char| super::super::stages::parsed::kv_word(c, '=');
    let inner = |c: char| in_word(c);
    let t = tokens(s, a);
    let r = s.skip(a as int);
    assert forall|i: int| 0 <= i < s.len() implies !other_space(#[trigger] s[i]) by {}
    if a >= s.len() {
        assert(r.len() == 0);
        assert(pairs =~= Seq::empty());
    } else if is_sep(s[a as int]) {
        assert(taken(k.ends, s[a as int])) by {
            assert(!other_space(s[a as int]));
        }
        assert(r[0] == s[a as int]);
        assert(r.skip(1) =~= s.skip(a + 1int));
        if s[a as int] != ' ' {
            lemma_run(r, word);
            let w = run(r, word);
            assert(word(r[0]));
            assert(w > 0);
            if w < r.len() && r[w as int] == '=' {
                assert(!kv_key(r.take(w as int)[0]));
            }
            assert(w >= r.len() || r[w as int] == ' ');
            lemma_word_tail(r, 1);
        }
        lemma_tokens(k, m, s, a + 1, pairs);
        assert(run_end(s, a, k.ends) == run_end(s, a + 1, k.ends));
    } else {
        assert(!taken(k.ends, s[a as int])) by {
            assert(!other_space(s[a as int]));
        }
        assert(run_end(s, a, k.ends) == a);
        lemma_run(r, inner);
        lemma_run(r, word);
        let n = run(r, inner);
        let n2 = run(r, word);
        let w = a + n;
        assert(n <= n2) by {
            if n2 < n {
                assert(inner(r[n2 as int]));
                assert(!word(r[n2 as int]));
            }
        }
        assert(r[0] == s[a as int]);
        if w < s.len() {
            assert(r[n as int] == s[w as int]);
        }
        if w < s.len() && s[w as int] == '=' {
            let (end, more, head) = lemma_pair_step(k, m, s, a, pairs);
            lemma_tokens(k, m, s, end, more);
            let tail = tokens(s, end);
            assert(t == seq![head] + tail);
            assert(t.skip(1) =~= tail);
            lemma_cons(k, s, head, tail);
        } else {
            let head = lemma_word_step(k, m, s, a, pairs);
            lemma_tokens(k, m, s, w as nat, pairs);
            let tail = tokens(s, w as nat);
            assert(t == seq![head] + tail);
            assert(t.skip(1) =~= tail);
            lemma_cons(k, s, head, tail);
        }
    }
}

/// One good token before good tokens that follow it.
proof fn lemma_cons(k: Classes, s: Text, head: Token, tail: Seq<Token>)
    requires
        good(s, head),
        forall|i: int| 0 <= i < tail.len() ==> good(s, #[trigger] tail[i]),
        chain(s, k.ends, tail),
        tail.len() == 0 ==> run_end(s, head.end, k.ends) == s.len(),
        tail.len() > 0 ==> tail[0].start == run_end(s, head.end, k.ends),
        tail.len() > 0 ==> head.end < run_end(s, head.end, k.ends),
    ensures
        forall|i: int|
            0 <= i < (seq![head] + tail).len() ==> good(s, #[trigger] (seq![head] + tail)[i]),
        chain(s, k.ends, seq![head] + tail),
{
    let t = seq![head] + tail;
    assert forall|i: int| 0 <= i < t.len() implies good(s, #[trigger] t[i]) by {
        if i > 0 {
            assert(t[i] == tail[i - 1]);
        }
    }
    assert forall|i: int| 0 <= i < t.len() implies {
        let next = run_end(s, (#[trigger] t[i]).end, k.ends);
        if i + 1 < t.len() {
            t[i].end < next && t[i + 1].start == next
        } else {
            next == s.len()
        }
    } by {
        if i > 0 {
            assert(t[i] == tail[i - 1]);
            if i + 1 < t.len() {
                assert(t[i + 1] == tail[i]);
            }
        } else if tail.len() > 0 {
            assert(t[1] == tail[0]);
        }
    }
}

// ---- The key's tree
proof fn lemma_literal(k: Classes, m: More, name: Text, s: Text, st: State)
    requires
        fits_more(k, m),
        st.at <= s.len(),
    ensures
        outcomes(literal(m, name), s, st) == if st.at + name.len() <= s.len() && s.subrange(
            st.at as int,
            st.at + name.len() as int,
        ) == name {
            seq![place(st.at + name.len(), st)]
        } else {
            Seq::<State>::empty()
        },
    decreases name.len(),
{
    if name.len() == 0 {
        assert(s.subrange(st.at as int, st.at as int) =~= name);
        assert(outcomes(literal(m, name), s, st) =~= seq![st]);
    } else {
        let c = name[0];
        let others = name.skip(1);
        let head = (m.exact)(c);
        let after = literal(m, others);
        let then = and_then(after, s);
        lemma_one(head, s, st);
        assert(outcomes(literal(m, name), s, st) == each(outcomes(one(head), s, st), then));
        if st.at < s.len() && s[st.at as int] == c {
            let x = place(st.at + 1, st);
            assert(taken(head, s[st.at as int]));
            assert(seq![x].skip(1) =~= Seq::<State>::empty());
            assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
            assert(each(seq![x], then) == then(x) + each(seq![x].skip(1), then));
            assert(then(x) + Seq::<State>::empty() =~= then(x));
            lemma_literal(k, m, others, s, x);
            if st.at + name.len() <= s.len() {
                let all = s.subrange(st.at as int, st.at + name.len() as int);
                let tail = s.subrange(x.at as int, x.at + others.len() as int);
                assert(all =~= seq![c] + tail);
                assert(name =~= seq![c] + others);
                if tail == others {
                    assert(all == name);
                }
                if all == name {
                    assert(tail =~= all.skip(1));
                }
            }
        } else {
            if st.at < s.len() {
                assert(!taken(head, s[st.at as int]));
            }
            assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
            if st.at + name.len() <= s.len() {
                assert(s.subrange(st.at as int, st.at + name.len() as int)[0] == s[st.at as int]);
            }
        }
    }
}

/// The key of a pair that `kvParse()` is asked for.
pub open spec fn a_key(name: Text) -> bool {
    name.len() > 0 && forall|i: int| 0 <= i < name.len() ==> kv_key(#[trigger] name[i])
}

/// No ` = ` before a token, and then the key, quoted or not: where the expression's
/// rest goes, from a token's start.
proof fn lemma_to_key(k: Classes, m: More, name: Text, last: Place, once: bool, s: Text, st: State)
    requires
        fits_more(k, m),
        a_key(name),
        st.at <= s.len(),
        st.at >= 2 ==> s[st.at - 2] != '=',
        !(st.at < s.len() && (s[st.at as int] == '"' || s[st.at as int] == '\'')),
    ensures
        outcomes(rest(k, m, name, last, once), s, st) == each(
            outcomes(literal(m, name), s, st),
            and_then(row(sign(k, m), value(k, last, once)), s),
        ),
{
    let spaced = row(one(m.space), row(one(k.equals), one(m.space)));
    let behind = Tree::Behind(Box::new(spaced), true, 3, 3);
    let plain = literal(m, name);
    let dq = literal(m, quoted_text('"', name));
    let sq = literal(m, quoted_text('\'', name));
    let alts = either(plain, either(dq, sq));
    let sv = row(sign(k, m), value(k, last, once));
    let after = row(alts, sv);
    // No ` = ` stands before.
    let low = if 3 <= st.at {
        (st.at - 3) as nat
    } else {
        0
    };
    assert(!leads_here(spaced, s, st, low, 3)) by {
        if low + 3 <= st.at {
            let x = State { at: low, groups: st.groups };
            lemma_one(m.space, s, x);
            let rest2 = row(one(k.equals), one(m.space));
            assert(outcomes(spaced, s, x) == each(
                outcomes(one(m.space), s, x),
                and_then(rest2, s),
            ));
            if taken(m.space, s[low as int]) {
                let y = State { at: low + 1, groups: st.groups };
                lemma_one(k.equals, s, y);
                assert(!taken(k.equals, s[y.at as int]));
                assert(each(Seq::<State>::empty(), and_then(one(m.space), s)) =~= Seq::empty());
                assert(outcomes(rest2, s, y) =~= Seq::<State>::empty());
                assert(seq![y].skip(1) =~= Seq::<State>::empty());
                assert(each(Seq::<State>::empty(), and_then(rest2, s)) =~= Seq::empty());
                assert(each(seq![y], and_then(rest2, s)) =~= Seq::empty());
            } else {
                assert(each(Seq::<State>::empty(), and_then(rest2, s)) =~= Seq::empty());
            }
            assert(outcomes(spaced, s, x) =~= Seq::<State>::empty());
            assert(!leads_here(spaced, s, st, low + 1, 3));
        }
    }
    assert(outcomes(behind, s, st) =~= seq![st]);
    assert(outcomes(rest(k, m, name, last, once), s, st) == each(
        outcomes(behind, s, st),
        and_then(after, s),
    ));
    assert(seq![st].skip(1) =~= Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), and_then(after, s)) =~= Seq::empty());
    assert(each(seq![st], and_then(after, s)) =~= outcomes(after, s, st));
    // The key without quotes: no quote stands here.
    lemma_literal(k, m, quoted_text('"', name), s, st);
    lemma_literal(k, m, quoted_text('\'', name), s, st);
    assert forall|q: char|
        (q == '"' || q == '\'') && st.at + name.len() + 2 <= s.len() implies s.subrange(
        st.at as int,
        st.at + #[trigger] quoted_text(q, name).len() as int,
    ) != quoted_text(q, name) by {
        let all = s.subrange(st.at as int, st.at + quoted_text(q, name).len() as int);
        assert(all[0] == s[st.at as int]);
        assert(quoted_text(q, name)[0] == q);
    }
    assert(quoted_text('"', name).len() == name.len() + 2);
    assert(quoted_text('\'', name).len() == name.len() + 2);
    let others = either(dq, sq);
    assert(outcomes(others, s, st) == outcomes(dq, s, st) + outcomes(sq, s, st));
    assert(outcomes(alts, s, st) == outcomes(plain, s, st) + outcomes(others, s, st));
    assert(outcomes(alts, s, st) =~= outcomes(plain, s, st));
}

/// The rest finds nothing at a token that is no pair of the key.
proof fn lemma_other(
    k: Classes,
    m: More,
    name: Text,
    last: Place,
    once: bool,
    s: Text,
    st: State,
    t: Token,
)
    requires
        fits_more(k, m),
        kv_plain(s),
        a_key(name),
        good(s, t),
        st.at == t.start,
        !(t.pair && name == s.subrange(t.start as int, t.key_end as int)),
    ensures
        outcomes(rest(k, m, name, last, once), s, st).len() == 0,
{
    let p = t.start;
    assert(!other_space(s[p as int]));
    if t.pair {
        assert(kv_key(s[p as int]));
    } else {
        assert(in_word(s[p as int]));
    }
    lemma_to_key(k, m, name, last, once, s, st);
    lemma_literal(k, m, name, s, st);
    let sv = row(sign(k, m), value(k, last, once));
    let then = and_then(sv, s);
    let found = outcomes(literal(m, name), s, st);
    if found.len() > 0 {
        let q = (p + name.len()) as nat;
        let x = place(q, st);
        assert(found =~= seq![x]);
        assert forall|i: int| p <= i < q implies kv_key(#[trigger] s[i]) by {
            assert(s.subrange(p as int, q as int)[i - p] == name[i - p]);
        }
        // No sign stands behind the key's characters.
        assert(!(q < s.len() && s[q as int] == '=') && !(q + 1 < s.len() && s[q as int] == ' '
            && s[q + 1int] == '=')) by {
            if t.pair {
                let w = t.key_end;
                if q > w {
                    assert(kv_key(s[w as int]));
                }
                if q < w {
                    assert(kv_key(s[q as int]));
                }
            } else {
                if q > t.end {
                    assert(kv_key(s[t.end as int]));
                }
                if q < t.end {
                    assert(in_word(s[q as int]));
                }
            }
        }
        super::kv_part::lemma_sign(k, m, s, x);
        assert(each(Seq::<State>::empty(), and_then(value(k, last, once), s)) =~= Seq::empty());
        assert(outcomes(sv, s, x) =~= Seq::<State>::empty());
        assert(seq![x].skip(1) =~= Seq::<State>::empty());
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
        assert(each(seq![x], then) =~= Seq::empty());
    } else {
        assert(each(found, then) =~= Seq::empty());
    }
}

/// A state whose groups are those held, but one that holds a value.
pub open spec fn holds_value(x: State, st: State, s: Text, v: Text) -> bool {
    exists|group: int, a: nat, b: nat|
        {
            &&& 0 <= group < 3
            &&& a <= b <= s.len()
            &&& s.subrange(a as int, b as int) == v
            &&& (#[trigger] st.groups.update(group, Some((a, b)))) == x.groups
        }
}

/// The rest finds the value at a pair of the key.
proof fn lemma_mine(
    k: Classes,
    m: More,
    name: Text,
    last: Place,
    once: bool,
    s: Text,
    st: State,
    t: Token,
)
    requires
        fits_more(k, m),
        kv_plain(s),
        a_key(name),
        good(s, t),
        st.at == t.start,
        st.groups.len() == 3,
        is_place(last, s, s.len() as int),
        t.pair,
        name == s.subrange(t.start as int, t.key_end as int),
    ensures
        outcomes(rest(k, m, name, last, once), s, st).len() > 0,
        holds_value(outcomes(rest(k, m, name, last, once), s, st)[0], st, s, value_of_pair(s, t)),
{
    let p = t.start;
    let w = t.key_end;
    assert(!other_space(s[p as int]));
    assert(kv_key(s[p as int]));
    lemma_to_key(k, m, name, last, once, s, st);
    lemma_literal(k, m, name, s, st);
    let sv = row(sign(k, m), value(k, last, once));
    let x = place(w, st);
    let v = place(w + 1, st);
    assert(outcomes(literal(m, name), s, st) =~= seq![x]);
    assert(seq![x].skip(1) =~= Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), and_then(sv, s)) =~= Seq::empty());
    assert(each(seq![x], and_then(sv, s)) =~= outcomes(sv, s, x));
    super::kv_part::lemma_sign(k, m, s, x);
    let then = and_then(value(k, last, once), s);
    assert(seq![v].skip(1) =~= Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
    assert(each(seq![v], then) =~= outcomes(value(k, last, once), s, v));
    assert(outcomes(sv, s, x) == each(outcomes(sign(k, m), s, x), then));
    assert(outcomes(rest(k, m, name, last, once), s, st) =~= outcomes(value(k, last, once), s, v));
    let given = kv_value(s.skip(w + 1int), '=')->0;
    lemma_value(k, last, once, s, v, given.0, given.1);
}

/// Neither `part` nor the rest begins at a separator or at the end.
proof fn lemma_dead_at(k: Classes, m: More, name: Text, last: Place, once: bool, s: Text, st: State)
    requires
        fits_more(k, m),
        kv_plain(s),
        a_key(name),
    ensures
        dead(part(k, m, once), k.ends, rest(k, m, name, last, once), s, st),
{
    let piece = part(k, m, once);
    let after = rest(k, m, name, last, once);
    assert forall|q: nat|
        q <= s.len() && (q == s.len() || taken(k.ends, s[q as int])) implies #[trigger] outcomes(
        piece,
        s,
        place(q, st),
    ).len() == 0 && outcomes(after, s, place(q, st)).len() == 0 by {
        let here = place(q, st);
        if q < s.len() {
            assert(!other_space(s[q as int]));
            assert(is_sep(s[q as int]));
            assert(!taken(m.word, s[q as int]) && !taken(m.key, s[q as int]));
            assert(!taken(k.double, s[q as int]) && !taken(k.single, s[q as int]));
        }
        // `part`.

        lemma_some(m.word, s, once, here);
        lemma_some(m.key, s, once, here);
        super::kv_part::lemma_keys_at_sep(k, m, once, s, here);
        let sv = row(sign(k, m), super::kv_part::given(k, m, once));
        assert(each(Seq::<State>::empty(), and_then(sv, s)) =~= Seq::empty());
        assert(outcomes(row(keys(k, m, once), sv), s, here) =~= Seq::<State>::empty());
        assert(outcomes(piece, s, here) == outcomes(row(keys(k, m, once), sv), s, here) + outcomes(
            many(m.word, 1, once),
            s,
            here,
        ));
        // The rest.
        let alts = either(
            literal(m, name),
            either(literal(m, quoted_text('"', name)), literal(m, quoted_text('\'', name))),
        );
        let then = row(alts, row(sign(k, m), value(k, last, once)));
        lemma_literal(k, m, name, s, here);
        lemma_literal(k, m, quoted_text('"', name), s, here);
        lemma_literal(k, m, quoted_text('\'', name), s, here);
        assert forall|t: Text|
            t.len() > 0 && (kv_key(t[0]) || t[0] == '"' || t[0] == '\'') && q + t.len()
                <= s.len() implies #[trigger] s.subrange(q as int, q + t.len() as int) != t by {
            assert(s.subrange(q as int, q + t.len() as int)[0] == s[q as int]);
        }
        assert(kv_key(name[0]));
        assert(quoted_text('"', name)[0] == '"');
        assert(quoted_text('\'', name)[0] == '\'');
        let others = either(
            literal(m, quoted_text('"', name)),
            literal(m, quoted_text('\'', name)),
        );
        assert(outcomes(others, s, here) == outcomes(literal(m, quoted_text('"', name)), s, here)
            + outcomes(literal(m, quoted_text('\'', name)), s, here));
        assert(outcomes(alts, s, here) == outcomes(literal(m, name), s, here) + outcomes(
            others,
            s,
            here,
        ));
        assert(outcomes(alts, s, here) =~= Seq::<State>::empty());
        assert(each(Seq::<State>::empty(), and_then(row(sign(k, m), value(k, last, once)), s))
            =~= Seq::empty());
        assert(outcomes(then, s, here) =~= Seq::<State>::empty());
        let behind = Tree::Behind(
            Box::new(row(one(m.space), row(one(k.equals), one(m.space)))),
            true,
            3,
            3,
        );
        let found = outcomes(behind, s, here);
        assert(found =~= seq![here] || found =~= Seq::<State>::empty());
        assert(each(Seq::<State>::empty(), and_then(then, s)) =~= Seq::empty());
        if found.len() > 0 {
            assert(found.skip(1) =~= Seq::<State>::empty());
            assert(each(found, and_then(then, s)) =~= Seq::empty());
        } else {
            assert(each(found, and_then(then, s)) =~= Seq::empty());
        }
    }
}

// ---- The whole
/// Where each token begins and ends.
pub open spec fn places(t: Seq<Token>) -> Seq<(nat, nat)> {
    t.map_values(|x: Token| (x.start, x.end))
}

proof fn lemma_last_joined(a: Seq<(Text, Text)>, b: Seq<(Text, Text)>, key: Text)
    ensures
        last_of(a + b, key) == match last_of(b, key) {
            Some(v) => Some(v),
            None => last_of(a, key),
        },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).last() == b.last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_last_joined(a, b.drop_last(), key);
    }
}

/// What the rest finds at the last token where it does is the key's last value.
proof fn lemma_picked(
    k: Classes,
    m: More,
    name: Text,
    last: Place,
    once: bool,
    s: Text,
    st: State,
    t: Seq<Token>,
    i: int,
)
    requires
        fits_more(k, m),
        kv_plain(s),
        a_key(name),
        st.groups.len() == 3,
        is_place(last, s, s.len() as int),
        forall|n: int| 0 <= n < t.len() ==> good(s, #[trigger] t[n]),
        0 <= i <= t.len(),
    ensures
        ({
            let found = picked_at(places(t), rest(k, m, name, last, once), s, st, i);
            match last_of(pairs_of(s, t.skip(i)), name) {
                Some(v) => found is Some && holds_value(found->0, st, s, v),
                None => found is None,
            }
        }),
    decreases t.len() - i,
{
    let after = rest(k, m, name, last, once);
    if i < t.len() {
        lemma_picked(k, m, name, last, once, s, st, t, i + 1);
        let x = t[i];
        assert(good(s, x));
        let here = place(x.start, st);
        assert(places(t)[i] == (x.start, x.end));
        assert(t.skip(i)[0] == x);
        assert(t.skip(i).skip(1) =~= t.skip(i + 1));
        let tail = pairs_of(s, t.skip(i + 1));
        let mine = x.pair && name == s.subrange(x.start as int, x.key_end as int);
        if mine {
            lemma_mine(k, m, name, last, once, s, here, x);
        } else {
            lemma_other(k, m, name, last, once, s, here, x);
        }
        if x.pair {
            let head = seq![(s.subrange(x.start as int, x.key_end as int), value_of_pair(s, x))];
            lemma_last_joined(head, tail, name);
            assert(head.drop_last() =~= Seq::<(Text, Text)>::empty());
            assert(last_of(head.drop_last(), name) is None);
        }
    } else {
        assert(t.skip(i) =~= Seq::<Token>::empty());
    }
}

/// `^[\s,]*(?:part[\s,]+)*(?<! = )(?:k|"k"|'k')(?: = |=)value`.
pub open spec fn whole(k: Classes, m: More, name: Text, last: Place, once: bool) -> Tree {
    row(
        Tree::At(Place::Start),
        row(
            many(k.ends, 0, once),
            row(
                Tree::Repeat(
                    Box::new(body(part(k, m, once), k.ends, once)),
                    0,
                    None,
                    How::Greedy,
                    once,
                ),
                rest(k, m, name, last, once),
            ),
        ),
    )
}

/// Before the first token only the longest run of separators leads on.
proof fn lemma_lead(
    piece: Tree,
    sep: Class,
    after: Tree,
    s: Text,
    once: bool,
    st: State,
    then: spec_fn(State) -> Seq<State>,
    low: nat,
    end: nat,
)
    requires
        dead(piece, sep, after, s, st),
        low <= end <= s.len(),
        forall|q: int| low <= q < end ==> taken(sep, #[trigger] s[q]),
        forall|q: nat|
            q <= s.len() ==> #[trigger] then(place(q, st)) == from(
                piece,
                sep,
                after,
                s,
                once,
                false,
                place(q, st),
            ),
    ensures
        each(down(st.groups, low, end), then) == then(place(end, st)),
    decreases end - low,
{
    let none = Seq::<State>::empty();
    assert(each(none, then) =~= none);
    if low >= end {
        let x = place(end, st);
        assert(down(st.groups, low, end) =~= seq![x]);
        assert(seq![x].skip(1) =~= none);
        assert(each(seq![x], then) =~= then(x));
    } else {
        let more = down(st.groups, low + 1, end);
        let x = place(low, st);
        assert(down(st.groups, low, end) =~= more + seq![x]);
        lemma_lead(piece, sep, after, s, once, st, then, (low + 1) as nat, end);
        super::kv_repeat::lemma_each_joined(more, seq![x], then);
        assert(taken(sep, s[low as int]));
        super::kv_repeat::lemma_dead(piece, sep, after, s, once, false, st, low);
        let only = and_then(after, s);
        assert(seq![x].skip(1) =~= none);
        assert(each(none, only) =~= none);
        assert(each(seq![x], only) =~= none);
        assert(then(x) == from(piece, sep, after, s, once, false, x));
        assert(then(x) =~= none);
        assert(each(seq![x], then) =~= none);
        assert(then(place(end, st)) + none =~= then(place(end, st)));
    }
}

/// The words and pairs of a text are tokens as `part` takes them.
proof fn lemma_tokens_of(k: Classes, m: More, once: bool, s: Text, st: State, t: Seq<Token>)
    requires
        fits_more(k, m),
        kv_plain(s),
        forall|i: int| 0 <= i < t.len() ==> good(s, #[trigger] t[i]),
        chain(s, k.ends, t),
    ensures
        tokens_of(places(t), part(k, m, once), k.ends, s, st),
{
    let piece = part(k, m, once);
    assert forall|i: int| 0 <= i < places(t).len() implies {
        let (start, stop) = #[trigger] places(t)[i];
        let next = run_end(s, stop, k.ends);
        &&& start < stop <= s.len()
        &&& super::kv_repeat::stops(piece, k.ends, s, place(start, st), stop)
        &&& stop < next ==> super::kv_repeat::reaches(piece, s, place(start, st), stop)
        &&& if i + 1 < places(t).len() {
            stop < next && places(t)[i + 1].0 == next
        } else {
            next == s.len()
        }
    } by {
        let x = t[i];
        assert(places(t)[i] == (x.start, x.end));
        assert(good(s, x));
        if x.pair {
            lemma_pair(k, m, once, s, place(x.start, st), x.key_end, x.end);
        } else {
            lemma_word(k, m, once, s, place(x.start, st), x.end);
        }
        if i + 1 < t.len() {
            assert(places(t)[i + 1] == (t[i + 1].start, t[i + 1].end));
        }
    }
}

/// `^` and the separators before the first token lead to it.
proof fn lemma_start(k: Classes, m: More, name: Text, last: Place, once: bool, s: Text, st: State)
    requires
        fits_more(k, m),
        kv_plain(s),
        a_key(name),
        st.at == 0,
    ensures
        outcomes(whole(k, m, name, last, once), s, st) == from(
            part(k, m, once),
            k.ends,
            rest(k, m, name, last, once),
            s,
            once,
            false,
            place(run_end(s, 0, k.ends), st),
        ),
{
    let piece = part(k, m, once);
    let after = rest(k, m, name, last, once);
    let rep = Tree::Repeat(Box::new(body(piece, k.ends, once)), 0, None, How::Greedy, once);
    let repeated = row(rep, after);
    let led = row(many(k.ends, 0, once), repeated);
    let none = Seq::<State>::empty();
    // `^`.
    reveal(is_place);
    assert(outcomes(Tree::At(Place::Start), s, st) =~= seq![st]);
    assert(seq![st].skip(1) =~= none);
    assert(each(none, and_then(led, s)) =~= none);
    assert(each(seq![st], and_then(led, s)) =~= outcomes(led, s, st));
    assert(outcomes(whole(k, m, name, last, once), s, st) == each(
        outcomes(Tree::At(Place::Start), s, st),
        and_then(led, s),
    ));
    // The separators.
    let then = and_then(repeated, s);
    lemma_greedy(k.ends, s, once, false, st);
    let end = run_end(s, 0, k.ends);
    lemma_run_end(s, 0, k.ends);
    assert(outcomes(many(k.ends, 0, once), s, st) == down(st.groups, 0, end));
    lemma_dead_at(k, m, name, last, once, s, st);
    assert forall|q: nat| q <= s.len() implies #[trigger] then(place(q, st)) == from(
        piece,
        k.ends,
        after,
        s,
        once,
        false,
        place(q, st),
    ) by {
        let x = place(q, st);
        assert(then(x) == outcomes(repeated, s, x));
        assert(outcomes(repeated, s, x) == each(outcomes(rep, s, x), and_then(after, s)));
        assert(outcomes(rep, s, x) == passes(
            body(piece, k.ends, once),
            s,
            0,
            None,
            false,
            once,
            false,
            x,
        ));
    }
    lemma_lead(piece, k.ends, after, s, once, st, then, 0, end);
    assert(outcomes(led, s, st) == each(outcomes(many(k.ends, 0, once), s, st), then));
}

/// The expression that `kvParse()` takes a key's value with finds, on a text that the
/// meaning reads, the value of the key's last pair, and nothing where the key has none.
pub proof fn lemma_found(
    k: Classes,
    m: More,
    name: Text,
    last: Place,
    once: bool,
    s: Text,
    st: State,
    pairs: Seq<(Text, Text)>,
)
    requires
        fits_more(k, m),
        kv_plain(s),
        a_key(name),
        st.at == 0,
        st.groups.len() == 3,
        is_place(last, s, s.len() as int),
        kv_read(s, '=') == Some(pairs),
    ensures
        match last_of(pairs, name) {
            Some(v) => outcomes(whole(k, m, name, last, once), s, st).len() > 0 && holds_value(
                outcomes(whole(k, m, name, last, once), s, st)[0],
                st,
                s,
                v,
            ),
            None => outcomes(whole(k, m, name, last, once), s, st).len() == 0,
        },
{
    let piece = part(k, m, once);
    let after = rest(k, m, name, last, once);
    lemma_start(k, m, name, last, once, s, st);
    let end = run_end(s, 0, k.ends);
    lemma_run_end(s, 0, k.ends);
    lemma_dead_at(k, m, name, last, once, s, st);
    let none = Seq::<State>::empty();
    // The tokens.
    assert(s.skip(0) =~= s);
    lemma_tokens(k, m, s, 0, pairs);
    let t = tokens(s, 0);
    assert(t.skip(0) =~= t);
    lemma_picked(k, m, name, last, once, s, st, t, 0);
    if t.len() == 0 {
        assert(end == s.len());
        super::kv_repeat::lemma_dead(piece, k.ends, after, s, once, false, st, end);
        let x = place(end, st);
        assert(seq![x].skip(1) =~= none);
        assert(each(none, and_then(after, s)) =~= none);
        assert(each(seq![x], and_then(after, s)) =~= none);
        assert(from(piece, k.ends, after, s, once, false, x) =~= none);
        assert(picked_at(places(t), after, s, st, 0) is None);
    } else {
        lemma_tokens_of(k, m, once, s, st, t);
        assert(places(t)[0].0 == end);
        lemma_last(places(t), piece, k.ends, after, s, once, false, st, 0);
    }
}

} // verus!
