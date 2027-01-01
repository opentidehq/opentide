use super::*;

verus! {

/// `limit 1` of two rows without an order may give the second, and not both.
proof fn limit_one(s: Hunted, a: Row, b: Row)
    requires
        a.rank.len() == 0,
        b.rank.len() == 0,
    ensures
        ({
            let before = Flow {
                rows: seq![a, b],
                ways: Seq::empty(),
                sorted: false,
                events: true,
                clock: true,
            };
            &&& limited(s, Some(1u32), before, Flow { rows: seq![b], events: false, ..before })
            &&& !limited(s, Some(1u32), before, Flow { events: false, ..before })
        }),
{
    let before = Flow {
        rows: seq![a, b],
        ways: Seq::empty(),
        sorted: false,
        events: true,
        clock: true,
    };
    let turn = seq![1int, 0int];
    assert(is_order(turn, 2));
    assert(in_turn(before, turn));
    assert(taken(before.rows, turn, 1) =~= seq![b]);
    assert(same_rows(seq![b], taken(before.rows, turn, 1)));
}

/// A `limit` without a number keeps 10 rows.
proof fn limit_unsaid(s: Hunted)
    ensures
        most(s, None) == 10,
{
}

/// A count over the whole of a table of two rows is 2 on each: 1 is refused.
proof fn count_refused(s: Hunted, w: Window, from: Flow, to: Flow, which: Seq<int>)
    requires
        w.gives is Count,
        !w.so_far,
        from.rows.len() == 2,
        to.rows.len() == 2,
        is_order(which, 2),
        value_at(to.rows[0].cols, w.column@) == Value::Int(1),
    ensures
        !window_held(s, w, Seq::empty(), from, to, which),
{
    if window_held(s, w, Seq::empty(), from, to, which) {
        assert(window_whole(s, w, Seq::empty(), from, to.rows[0].cols));
        let turn = choose|turn: Seq<int>| #[trigger]
            is_order(turn, from.rows.len()) && (window_value(
                s,
                w,
                Seq::empty(),
                from,
                turn,
            ) matches Some(v) ==> value_at(to.rows[0].cols, w.column@) == v);
        assert(window_value(s, w, Seq::empty(), from, turn) == Some(Value::Int(2)));
    }
}

/// A number is ranked as it is, and a format without a column is a box.
proof fn small_things(s: Hunted)
    ensures
        rank_value(s, None, Value::Int(3)) == Value::Int(3),
        parse_is_box(Seq::empty()),
        !columns_is_box(Seq::empty()),
{
    reveal(Seq::filter);
    assert(column_names(Seq::empty()).len() == 0);
}

} // verus!
