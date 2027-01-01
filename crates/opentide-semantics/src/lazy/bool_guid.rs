//! The same for `bool` and `guid`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// A word leads behind it, where it stands.
pub(super) proof fn lemma_word_outcomes(w: Seq<(char, char)>, s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(word_row(w), s, st) == if word_at(s, st.at as int, w) {
            seq![moved(st, w.len())]
        } else {
            Seq::<State>::empty()
        },
    decreases w.len(),
{
    if w.len() == 0 {
        assert(moved(st, 0) == st);
    } else {
        let (a, b) = w[0];
        let item = Tree::One(pair_class(a, b), false);
        let rest = word_row(w.skip(1));
        let then = and_then(rest, s);
        assert(outcomes(word_row(w), s, st) == each(outcomes(item, s, st), then));
        lemma_one_of(pair_class(a, b), false, s, st);
        if st.at < s.len() {
            lemma_pair_takes(a, b, s[st.at as int]);
        }
        let more = st.at < s.len() && (s[st.at as int] == a || s[st.at as int] == b);
        if more {
            let x = moved(st, 1);
            lemma_each_one(x, then);
            lemma_word_outcomes(w.skip(1), s, x);
            assert(moved(x, w.skip(1).len()) == moved(st, w.len()));
        } else {
            lemma_each_none(then);
        }
        assert(word_at(s, st.at as int, w) <==> more && word_at(s, st.at + 1int, w.skip(1))) by {
            if word_at(s, st.at as int, w) {
                assert(s[st.at + 0int] == w[0].0 || s[st.at + 0int] == w[0].1);
                assert forall|k: int| 0 <= k < w.skip(1).len() implies s[st.at + 1int + k] == (
                #[trigger] w.skip(1)[k]).0 || s[st.at + 1int + k] == w.skip(1)[k].1 by {
                    assert(s[st.at + (k + 1)] == w[k + 1].0 || s[st.at + (k + 1)] == w[k + 1].1);
                }
            }
            if more && word_at(s, st.at + 1int, w.skip(1)) {
                assert forall|k: int| 0 <= k < w.len() implies s[st.at + k] == (#[trigger] w[k]).0
                    || s[st.at + k] == w[k].1 by {
                    if k > 0 {
                        assert(w.skip(1)[k - 1] == w[k]);
                        assert(s[st.at + 1int + (k - 1)] == w.skip(1)[k - 1].0 || s[st.at + 1int + (
                        k - 1)] == w.skip(1)[k - 1].1);
                    }
                }
            }
        }
    }
}

/// What a class of two forms takes.
pub(super) proof fn lemma_pair_takes(a: char, b: char, c: char)
    ensures
        takes(pair_class(a, b), false, c) == (c == a || c == b),
{
    assert(pair_class(a, b)[0] == range(a, a) && pair_class(a, b)[1] == range(b, b));
    lemma_in_range(a, a, c);
    lemma_in_range(b, b, c);
}

/// A part of a text is a word where the word stands there and ends it.
pub(super) proof fn lemma_word_part(s: Text, at: nat, t: int, w: Seq<(char, char)>)
    requires
        at <= t <= s.len(),
    ensures
        is_word(s.subrange(at as int, t), w) <==> t == at + w.len() && word_at(s, at as int, w),
{
    let part = s.subrange(at as int, t);
    if t == at + w.len() {
        if is_word(part, w) {
            assert forall|k: int| 0 <= k < w.len() implies s[at + k] == (#[trigger] w[k]).0 || s[at
                + k] == w[k].1 by {
                assert(part[0int + k] == w[k].0 || part[0int + k] == w[k].1);
            }
        }
        if word_at(s, at as int, w) {
            assert forall|k: int| 0 <= k < w.len() implies part[0int + k] == (#[trigger] w[k]).0
                || part[0int + k] == w[k].1 by {
                assert(s[at + k] == w[k].0 || s[at + k] == w[k].1);
            }
        }
    }
}

/// `true`, `false` or a whole number lead to the places a token takes.
pub(super) proof fn lemma_bool_places(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(bool_row(), s, st) == met_down(
            Bit::Token(Kind::Bool),
            s,
            st,
            None,
            s.len() as int,
        ),
{
    let y = if st.at < s.len() && (s[st.at as int] == '-' || s[st.at as int] == '+') {
        (st.at + 1) as nat
    } else {
        st.at
    };
    let end = number_end(s, y) as int;
    let yes = word_at(s, st.at as int, true_word());
    let no = word_at(s, st.at as int, false_word());
    lemma_whole_outcomes(s, st);
    lemma_whole_parts(s, st.at, y);
    lemma_word_outcomes(true_word(), s, st);
    lemma_word_outcomes(false_word(), s, st);
    let others = Tree::Either(Box::new(word_row(false_word())), Box::new(whole_row()));
    assert(outcomes(others, s, st) == outcomes(word_row(false_word()), s, st) + outcomes(
        whole_row(),
        s,
        st,
    ));
    assert(outcomes(bool_row(), s, st) == outcomes(word_row(true_word()), s, st) + outcomes(
        others,
        s,
        st,
    ));
    assert(outcomes(bool_row(), s, st) == outcomes(word_row(true_word()), s, st) + (outcomes(
        word_row(false_word()),
        s,
        st,
    ) + outcomes(whole_row(), s, st)));
    // A word starts with a letter, which no number does.
    if yes {
        assert(s[st.at + 0int] == true_word()[0].0 || s[st.at + 0int] == true_word()[0].1);
    }
    if no {
        assert(s[st.at + 0int] == false_word()[0].0 || s[st.at + 0int] == false_word()[0].1);
    }
    if yes || no {
        assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
            lemma_takes(c);
        }
        assert(span(digit_class(), false, s, st.at) == 0);
        assert(end == st.at);
    }
    let low = if yes {
        st.at + 4int
    } else if no {
        st.at + 5int
    } else {
        y + 1int
    };
    let high = if yes || no {
        low
    } else {
        end
    };
    if yes || no {
        assert(range_down(st, st.at + 1int, end, None) =~= Seq::<State>::empty());
        assert(range_down(st, low, low - 1, None) =~= Seq::<State>::empty());
        assert(range_down(st, low, low, None) =~= seq![there(st, low, None)]);
    }
    assert(outcomes(bool_row(), s, st) =~= range_down(st, low, high, None));
    assert forall|t: int| st.at <= t <= s.len() implies (#[trigger] meets(
        Bit::Token(Kind::Bool),
        s.subrange(st.at as int, t),
    ) <==> low <= t <= high) by {
        lemma_word_part(s, st.at, t, true_word());
        lemma_word_part(s, st.at, t, false_word());
        assert(meets(Bit::Token(Kind::Whole), s.subrange(st.at as int, t)) <==> y + 1 <= t <= end);
    }
    lemma_down_is(Bit::Token(Kind::Bool), s, st, None, low, high, s.len() as int);
}

/// `\}?` leads nowhere else from a place where no `}` stands.
proof fn lemma_no_back(s: Text, st: State, low: int, high: int)
    requires
        0 <= low,
        high <= s.len(),
        forall|k: int| low <= k <= high && k < s.len() ==> #[trigger] s[k] != '}',
    ensures
        each(range_down(st, low, high, None), and_then(guid_back(), s)) == range_down(
            st,
            low,
            high,
            None,
        ),
    decreases high - low + 1,
{
    let then = and_then(guid_back(), s);
    if low <= high {
        let x = there(st, high, None);
        lemma_no_back(s, st, low, high - 1);
        lemma_each_joined(seq![x], range_down(st, low, high - 1, None), then);
        lemma_each_one(x, then);
        lemma_back(s, x);
        if x.at < s.len() {
            assert(s[high] != '}');
        }
        assert(then(x) == seq![x]);
    } else {
        lemma_each_none(then);
    }
}

proof fn lemma_back(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(guid_back(), s, st) == if st.at < s.len() && s[st.at as int] == '}' {
            seq![moved(st, 1), st]
        } else {
            seq![st]
        },
{
    lemma_maybe_char('}', s, st);
    assert(outcomes(guid_back(), s, st) == each(
        outcomes(maybe_char('}'), s, st),
        and_then(Tree::Empty, s),
    ));
    lemma_each_empty(outcomes(maybe_char('}'), s, st), s);
}

/// The run and the `}` behind it: from thirty-two on to the end of the run, and one more
/// where a `}` stands there.
proof fn lemma_guid_tail(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        ({
            let r = (st.at + span(guid_class(), false, s, st.at)) as int;
            let high = if r >= st.at + 32 && r < s.len() && s[r] == '}' {
                r + 1
            } else {
                r
            };
            outcomes(before(guid_run(), guid_back()), s, st) == range_down(
                st,
                st.at + 32int,
                high,
                None,
            )
        }),
{
    let item = Tree::One(guid_class(), false);
    let r = (st.at + span(guid_class(), false, s, st.at)) as int;
    let low = st.at + 32int;
    let then = and_then(guid_back(), s);
    lemma_span(guid_class(), false, s, st.at);
    lemma_run_least(guid_class(), s, st, 32, false);
    assert(outcomes(guid_run(), s, st) == passes(item, s, 32, None, false, true, false, st));
    assert(outcomes(before(guid_run(), guid_back()), s, st) == each(
        outcomes(guid_run(), s, st),
        then,
    ));
    assert forall|k: int| st.at <= k < r implies #[trigger] s[k] != '}' by {
        assert(takes(guid_class(), false, s[k]));
        lemma_guid_takes(s[k]);
    }
    if r >= low {
        let x = there(st, r, None);
        let rest = range_down(st, low, r - 1, None);
        lemma_no_back(s, st, low, r - 1);
        lemma_each_joined(seq![x], rest, then);
        lemma_each_one(x, then);
        lemma_back(s, x);
        if r < s.len() && s[r] == '}' {
            let y = there(st, r + 1, None);
            assert(moved(x, 1) == y);
            assert(range_down(st, low, r + 1, None) =~= seq![y] + (seq![x] + rest));
            assert(seq![y, x] + rest =~= seq![y] + (seq![x] + rest));
        }
    } else {
        lemma_each_none(then);
        assert(range_down(st, low, r, None) =~= Seq::<State>::empty());
    }
}

proof fn lemma_guid_takes(c: char)
    ensures
        takes(guid_class(), false, c) == is_guid_char(c),
{
    assert(guid_class()[0] == range('-', '-') && guid_class()[1] == range('0', '9')
        && guid_class()[2] == range('A', 'F') && guid_class()[3] == range('a', 'f'));
    lemma_in_range('-', '-', c);
    lemma_in_range('0', '9', c);
    lemma_in_range('A', 'F', c);
    lemma_in_range('a', 'f', c);
}

/// A guid's tree leads to the places a token takes.
pub(super) proof fn lemma_guid_places(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(guid_row(), s, st) == met_down(
            Bit::Token(Kind::Guid),
            s,
            st,
            None,
            s.len() as int,
        ),
{
    let brace = st.at < s.len() && s[st.at as int] == '{';
    let y = if brace {
        moved(st, 1)
    } else {
        st
    };
    let after = before(guid_run(), guid_back());
    let n = span(guid_class(), false, s, y.at);
    let r = (y.at + n) as int;
    let low = y.at + 32int;
    let high = if r >= low && r < s.len() && s[r] == '}' {
        r + 1
    } else {
        r
    };
    lemma_span(guid_class(), false, s, y.at);
    lemma_guid_tail(s, y);
    lemma_down_same(st, y, low, high);
    lemma_maybe_char('{', s, st);
    assert(outcomes(guid_row(), s, st) == each(
        outcomes(maybe_char('{'), s, st),
        and_then(after, s),
    ));
    if brace {
        // A `{` is no character of the run.
        lemma_guid_tail(s, st);
        lemma_guid_takes('{');
        assert(span(guid_class(), false, s, st.at) == 0);
        assert(range_down(st, st.at + 32int, st.at as int, None) =~= Seq::<State>::empty());
        assert(seq![y, st] =~= seq![y] + seq![st]);
        lemma_each_joined(seq![y], seq![st], and_then(after, s));
        lemma_each_one(y, and_then(after, s));
        lemma_each_one(st, and_then(after, s));
        assert(outcomes(guid_row(), s, st) =~= outcomes(after, s, y));
    } else {
        lemma_each_one(st, and_then(after, s));
    }
    assert(outcomes(guid_row(), s, st) == range_down(st, low, high, None));
    assert forall|t: int| st.at <= t <= s.len() implies (#[trigger] meets(
        Bit::Token(Kind::Guid),
        s.subrange(st.at as int, t),
    ) <==> low <= t <= high) by {
        lemma_guid_part(s, st.at, y.at, t);
    }
    lemma_down_is(Bit::Token(Kind::Guid), s, st, None, low, high, s.len() as int);
}

/// A guid that starts at a place ends thirty-two past its `{` or further, and no further
/// than its run and a `}` behind that.
proof fn lemma_guid_part(s: Text, at: nat, y: nat, t: int)
    requires
        at <= t <= s.len(),
        at <= s.len(),
        y == if at < s.len() && s[at as int] == '{' {
            at + 1
        } else {
            at
        },
    ensures
        ({
            let r = (y + span(guid_class(), false, s, y)) as int;
            let high = if r >= y + 32 && r < s.len() && s[r] == '}' {
                r + 1
            } else {
                r
            };
            is_guid(s.subrange(at as int, t)) <==> y + 32 <= t <= high
        }),
{
    let part = s.subrange(at as int, t);
    let r = (y + span(guid_class(), false, s, y)) as int;
    lemma_span(guid_class(), false, s, y);
    assert forall|c: char| #[trigger] takes(guid_class(), false, c) == is_guid_char(c) by {
        lemma_guid_takes(c);
    }
    if t == at {
        return;
    }
    assert(part[0] == s[at as int]);
    assert(part[part.len() - 1] == s[t - 1]);
    let front: int = y - at;
    let back: int = if part.len() > front && part[part.len() - 1] == '}' {
        1
    } else {
        0
    };
    let end = t - back;
    assert(end - y == part.len() - front - back);
    // The run between the braces ends where the run from `y` may.
    assert((forall|k: int| front <= k < part.len() - back ==> is_guid_char(#[trigger] part[k]))
        <==> end <= r) by {
        if end <= r {
            assert forall|k: int| front <= k < part.len() - back implies is_guid_char(
                #[trigger] part[k],
            ) by {
                assert(part[k] == s[at + k]);
                assert(takes(guid_class(), false, s[at + k]));
            }
        } else if y <= r && r < end {
            assert(part[r - at] == s[r]);
            assert(!takes(guid_class(), false, s[r]));
        }
    }
    if r < s.len() && s[r] == '}' {
        assert(!takes(guid_class(), false, s[r]));
    }
    if back == 1 && y < t {
        assert(s[t - 1] == '}');
        assert(!is_guid_char('}'));
        if y <= t - 1 < r {
            assert(takes(guid_class(), false, s[t - 1]));
        }
    }
}

} // verus!
