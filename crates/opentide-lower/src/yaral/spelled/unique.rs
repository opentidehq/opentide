//! A column's name says which path it is: two paths that a reader makes, and that
//! are written the same, are the same steps.
//!
//! The name of a path is its steps behind one another (`spelled::written_as`): a
//! field's name after a dot, a place between brackets, a key between brackets
//! and quotes with its `"` and `\` escaped. The reader's names are letters,
//! digits and `_`, so a name never holds a dot or a bracket, and the text can be
//! read from its start one step at a time.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::int_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{Said, consumed, escaped, not_unnested, walk_step, walked, with_step, written_as};
#[cfg(verus_keep_ghost)]
use crate::yaral::fields::Raw;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Root, Step};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::step_of;

verus! {

/// A character of a name that the reader makes: a letter, a digit or `_`.
pub(in crate::yaral) open spec fn name_char(c: char) -> bool {
    c == '_' || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9')
}

/// A name that the reader makes (`opentide_yaral::lexer`: a letter or `_`, then
/// letters, digits and `_`). A digit may stand first here, which keeps this to
/// what the proof needs.
pub(in crate::yaral) open spec fn reader_name(name: Text) -> bool {
    name.len() > 0 && forall|i: int| 0 <= i < name.len() ==> name_char(#[trigger] name[i])
}

/// Whether every field's name of some steps is one that the reader makes.
pub(in crate::yaral) open spec fn reader_steps(steps: Seq<Step>) -> bool {
    forall|i: int|
        0 <= i < steps.len() ==> (#[trigger] steps[i] matches Step::Name(name) ==> reader_name(
            name,
        ))
}

/// One step's text, behind another one.
pub(in crate::yaral) open spec fn tok(step: Step) -> Text {
    match step {
        Step::Name(name) => seq!['.'] + name,
        Step::Place(at) => seq!['['] + int_text(at) + seq![']'],
        Step::Key(key) => seq!['[', '"'] + escaped(key) + seq!['"', ']'],
    }
}

/// The text of steps that each stand behind another one.
pub(in crate::yaral) open spec fn body(steps: Seq<Step>) -> Text
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        body(steps.drop_last()) + tok(steps.last())
    }
}

/// What a step adds to a name that is there already (`spelled::with_step`).
pub(in crate::yaral) open spec fn then(before: Text, step: Step) -> Text {
    match step {
        Step::Name(name) => if before.len() == 0 {
            name
        } else {
            before + seq!['.'] + name
        },
        other => before + tok(other),
    }
}

/// The text of the steps of a path (`spelled::written_as`), over the steps as the
/// query writes them.
pub(in crate::yaral) open spec fn spelled(steps: Seq<Step>) -> Text
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        then(spelled(steps.drop_last()), steps.last())
    }
}

/// The text of a step is not empty.
proof fn lemma_tok_len(step: Step)
    requires
        step matches Step::Name(name) ==> name.len() > 0,
    ensures
        tok(step).len() >= 2,
{
    if let Step::Place(at) = step {
        lemma_int_text(at);
    }
}

/// The text of a number: not empty, of `-` and digits, and a different one for
/// each number.
proof fn lemma_int_text(at: int)
    ensures
        int_text(at).len() > 0,
        forall|i: int|
            0 <= i < int_text(at).len() ==> (#[trigger] int_text(at)[i] == '-' || ('0' <= int_text(
                at,
            )[i] && int_text(at)[i] <= '9')),
        int_text(at)[0] == '-' ==> at < 0,
{
    if at < 0 {
        lemma_decimal((-at) as nat);
        let t = int_text(at);
        assert(t =~= seq!['-'] + opentide_semantics::text::decimal((-at) as nat));
        assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i] == '-' || ('0' <= t[i]
            && t[i] <= '9')) by {
            if i > 0 {
                assert(t[i] == opentide_semantics::text::decimal((-at) as nat)[i - 1]);
            }
        }
    } else {
        lemma_decimal(at as nat);
    }
}

/// Two numbers with one text are one.
proof fn lemma_int_text_unique(a: int, b: int)
    requires
        int_text(a) == int_text(b),
    ensures
        a == b,
{
    lemma_int_text(a);
    lemma_int_text(b);
    if a < 0 && b < 0 {
        lemma_decimal((-a) as nat);
        lemma_decimal((-b) as nat);
        let da = opentide_semantics::text::decimal((-a) as nat);
        let db = opentide_semantics::text::decimal((-b) as nat);
        assert(da =~= int_text(a).skip(1));
        assert(db =~= int_text(b).skip(1));
        assert(da == db);
    } else if a >= 0 && b >= 0 {
        lemma_decimal(a as nat);
        lemma_decimal(b as nat);
    } else if a < 0 {
        lemma_decimal(b as nat);
        assert(int_text(a)[0] == '-');
        assert('0' <= int_text(b)[0] && int_text(b)[0] <= '9');
    } else {
        lemma_decimal(a as nat);
        assert(int_text(b)[0] == '-');
        assert('0' <= int_text(a)[0] && int_text(a)[0] <= '9');
    }
}

/// What a character writes in a key.
pub(in crate::yaral) open spec fn unit(c: char) -> Text {
    if c == '"' || c == '\\' {
        seq!['\\', c]
    } else {
        seq![c]
    }
}

/// A key's text is that of its first character, then that of the others.
proof fn lemma_escaped_front(key: Text)
    requires
        key.len() > 0,
    ensures
        escaped(key) == unit(key[0]) + escaped(key.skip(1)),
    decreases key.len(),
{
    let last = key.last();
    if key.len() == 1 {
        assert(key.drop_last() =~= Seq::<char>::empty());
        assert(key.skip(1) =~= Seq::<char>::empty());
        assert(escaped(key.drop_last()) == Seq::<char>::empty());
        assert(escaped(key) =~= unit(key[0]));
    } else {
        lemma_escaped_front(key.drop_last());
        assert(key.drop_last().skip(1) =~= key.skip(1).drop_last());
        assert(key.skip(1).last() == last);
        assert(escaped(key.skip(1)) == escaped(key.skip(1).drop_last()) + unit(last));
        assert(escaped(key) == escaped(key.drop_last()) + unit(last));
        assert(unit(key.drop_last()[0]) == unit(key[0]));
    }
}

/// What a key's text is followed by tells where the key ends.
proof fn lemma_key_split(k1: Text, k2: Text, r1: Text, r2: Text)
    requires
        escaped(k1) + seq!['"', ']'] + r1 == escaped(k2) + seq!['"', ']'] + r2,
    ensures
        k1 == k2,
        r1 == r2,
    decreases k1.len(),
{
    let t1 = escaped(k1) + seq!['"', ']'] + r1;
    let t2 = escaped(k2) + seq!['"', ']'] + r2;
    if k1.len() == 0 {
        assert(escaped(k1) =~= Seq::<char>::empty());
        assert(t1[0] == '"');
        if k2.len() > 0 {
            lemma_escaped_front(k2);
            let u = unit(k2[0]);
            assert(t2[0] == u[0]);
            assert(u[0] != '"');
        }
        assert(k2.len() == 0);
        assert(escaped(k2) =~= Seq::<char>::empty());
        assert(r1 =~= t1.skip(2));
        assert(r2 =~= t2.skip(2));
    } else {
        if k2.len() == 0 {
            assert(escaped(k2) =~= Seq::<char>::empty());
            lemma_escaped_front(k1);
            let u = unit(k1[0]);
            assert(t1[0] == u[0]);
            assert(t2[0] == '"');
            assert(u[0] != '"');
        }
        assert(k2.len() > 0);
        lemma_escaped_front(k1);
        lemma_escaped_front(k2);
        let c1 = k1[0];
        let c2 = k2[0];
        let tail1 = escaped(k1.skip(1)) + seq!['"', ']'] + r1;
        let tail2 = escaped(k2.skip(1)) + seq!['"', ']'] + r2;
        assert(t1 =~= unit(c1) + tail1);
        assert(t2 =~= unit(c2) + tail2);
        assert(unit(c1)[0] == t1[0]);
        assert(unit(c2)[0] == t2[0]);
        let special1 = c1 == '"' || c1 == '\\';
        let special2 = c2 == '"' || c2 == '\\';
        assert(special1 == special2);
        assert(c1 == c2) by {
            if special1 {
                assert(unit(c1)[1] == c1);
                assert(unit(c2)[1] == c2);
                assert(t1[1] == t2[1]);
            }
        }
        if special1 {
            assert(tail1 =~= t1.skip(2));
            assert(tail2 =~= t2.skip(2));
        } else {
            assert(tail1 =~= t1.skip(1));
            assert(tail2 =~= t2.skip(1));
        }
        lemma_key_split(k1.skip(1), k2.skip(1), r1, r2);
        assert(k1 =~= seq![c1] + k1.skip(1));
        assert(k2 =~= seq![c2] + k2.skip(1));
    }
}

/// What may stand behind a step: nothing, or another step.
pub(in crate::yaral) open spec fn then_ok(rest: Text) -> bool {
    rest.len() == 0 || rest[0] == '.' || rest[0] == '['
}

/// A step's text, with what may follow it, is that of one step only.
proof fn lemma_tok_split(x: Step, y: Step, r1: Text, r2: Text)
    requires
        x matches Step::Name(a) ==> reader_name(a),
        y matches Step::Name(b) ==> reader_name(b),
        then_ok(r1),
        then_ok(r2),
        tok(x) + r1 == tok(y) + r2,
    ensures
        x == y,
        r1 == r2,
{
    let t1 = tok(x) + r1;
    let t2 = tok(y) + r2;
    lemma_tok_len(x);
    lemma_tok_len(y);
    match (x, y) {
        (Step::Name(a), Step::Name(b)) => {
            assert(t1[0] == '.');
            // The names are alike: neither can be longer, for a name's
            // character is none of those that may follow it.
            if a.len() < b.len() {
                assert(t1.len() >= 1 + a.len());
                if r1.len() == 0 {
                    assert(t1.len() == 1 + a.len());
                    assert(t2.len() >= 1 + b.len());
                    assert(false);
                } else {
                    assert(t1[(1 + a.len()) as int] == r1[0]);
                    assert(t2[(1 + a.len()) as int] == b[a.len() as int]);
                    assert(name_char(b[a.len() as int]));
                    assert(false);
                }
            }
            if b.len() < a.len() {
                if r2.len() == 0 {
                    assert(false);
                } else {
                    assert(t2[(1 + b.len()) as int] == r2[0]);
                    assert(t1[(1 + b.len()) as int] == a[b.len() as int]);
                    assert(name_char(a[b.len() as int]));
                    assert(false);
                }
            }
            assert(a.len() == b.len());
            assert(a =~= t1.subrange(1, 1 + a.len() as int));
            assert(b =~= t2.subrange(1, 1 + b.len() as int));
            assert(r1 =~= t1.skip(1 + a.len() as int));
            assert(r2 =~= t2.skip(1 + b.len() as int));
        },
        (Step::Name(a), Step::Place(_)) | (Step::Name(a), Step::Key(_)) => {
            assert(t1[0] == '.');
            assert(t2[0] == '[');
            assert(false);
        },
        (Step::Place(_), Step::Name(b)) | (Step::Key(_), Step::Name(b)) => {
            assert(t1[0] == '[');
            assert(t2[0] == '.');
            assert(false);
        },
        (Step::Place(a), Step::Place(b)) => {
            lemma_int_text(a);
            lemma_int_text(b);
            let da = int_text(a);
            let db = int_text(b);
            // The first `]` ends the number.
            if da.len() < db.len() {
                assert(t1[(1 + da.len()) as int] == ']');
                assert(t2[(1 + da.len()) as int] == db[da.len() as int]);
                assert(false);
            }
            if db.len() < da.len() {
                assert(t2[(1 + db.len()) as int] == ']');
                assert(t1[(1 + db.len()) as int] == da[db.len() as int]);
                assert(false);
            }
            assert(da =~= t1.subrange(1, 1 + da.len() as int));
            assert(db =~= t2.subrange(1, 1 + db.len() as int));
            lemma_int_text_unique(a, b);
            assert(r1 =~= t1.skip(2 + da.len() as int));
            assert(r2 =~= t2.skip(2 + db.len() as int));
        },
        (Step::Place(a), Step::Key(_)) => {
            lemma_int_text(a);
            assert(t1[1] == int_text(a)[0]);
            assert(t2[1] == '"');
            assert(false);
        },
        (Step::Key(_), Step::Place(b)) => {
            lemma_int_text(b);
            assert(t2[1] == int_text(b)[0]);
            assert(t1[1] == '"');
            assert(false);
        },
        (Step::Key(k1), Step::Key(k2)) => {
            assert(t1 =~= seq!['[', '"'] + (escaped(k1) + seq!['"', ']'] + r1));
            assert(t2 =~= seq!['[', '"'] + (escaped(k2) + seq!['"', ']'] + r2));
            assert(escaped(k1) + seq!['"', ']'] + r1 =~= t1.skip(2));
            assert(escaped(k2) + seq!['"', ']'] + r2 =~= t2.skip(2));
            lemma_key_split(k1, k2, r1, r2);
        },
    }
}

/// The text of some steps starts with a dot or a bracket, or is empty.
proof fn lemma_body_starts(steps: Seq<Step>)
    requires
        reader_steps(steps),
    ensures
        then_ok(body(steps)),
    decreases steps.len(),
{
    if steps.len() > 0 {
        lemma_body_front(steps);
        lemma_tok_len(steps[0]);
        let t = tok(steps[0]);
        assert(body(steps)[0] == t[0]);
    }
}

/// The text of steps is that of the first, then of the others.
proof fn lemma_body_front(steps: Seq<Step>)
    requires
        steps.len() > 0,
    ensures
        body(steps) == tok(steps[0]) + body(steps.skip(1)),
    decreases steps.len(),
{
    if steps.len() == 1 {
        assert(steps.drop_last() =~= Seq::<Step>::empty());
        assert(steps.skip(1) =~= Seq::<Step>::empty());
        assert(body(steps) =~= tok(steps[0]));
    } else {
        lemma_body_front(steps.drop_last());
        assert(steps.drop_last().skip(1) =~= steps.skip(1).drop_last());
        assert(steps.skip(1).last() == steps.last());
        assert(steps.drop_last()[0] == steps[0]);
        assert(body(steps) =~= tok(steps[0]) + body(steps.skip(1)));
    }
}

/// Two steps' texts that are one are the same steps.
pub(in crate::yaral) proof fn lemma_body_unique(a: Seq<Step>, b: Seq<Step>)
    requires
        reader_steps(a),
        reader_steps(b),
        body(a) == body(b),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            lemma_body_front(b);
            lemma_tok_len(b[0]);
            assert(body(b).len() >= 2);
        }
        assert(b.len() == 0);
    } else {
        if b.len() == 0 {
            lemma_body_front(a);
            lemma_tok_len(a[0]);
            assert(body(a).len() >= 2);
        }
        assert(b.len() > 0);
        lemma_body_front(a);
        lemma_body_front(b);
        let (a1, b1) = (a.skip(1), b.skip(1));
        assert(reader_steps(a1)) by {
            assert forall|i: int| 0 <= i < a1.len() implies (#[trigger] a1[i] matches Step::Name(
                name,
            ) ==> reader_name(name)) by {
                assert(a1[i] == a[i + 1]);
            }
        }
        assert(reader_steps(b1)) by {
            assert forall|i: int| 0 <= i < b1.len() implies (#[trigger] b1[i] matches Step::Name(
                name,
            ) ==> reader_name(name)) by {
                assert(b1[i] == b[i + 1]);
            }
        }
        lemma_body_starts(a1);
        lemma_body_starts(b1);
        assert(a[0] matches Step::Name(n) ==> reader_name(n));
        assert(b[0] matches Step::Name(n) ==> reader_name(n));
        lemma_tok_split(a[0], b[0], body(a1), body(b1));
        lemma_body_unique(a1, b1);
        assert(a =~= seq![a[0]] + a1);
        assert(b =~= seq![b[0]] + b1);
    }
}

/// The first step's text, with no dot before a name: what `spelled` writes
/// is the text of the steps with a dot before each name but the first.
pub(in crate::yaral) proof fn lemma_spelled_body(steps: Seq<Step>)
    requires
        reader_steps(steps),
    ensures
        steps.len() == 0 ==> spelled(steps).len() == 0,
        steps.len() > 0 ==> (if steps[0] is Name {
            seq!['.'] + spelled(steps) == body(steps)
        } else {
            spelled(steps) == body(steps)
        }),
    decreases steps.len(),
{
    if steps.len() == 1 {
        assert(steps.drop_last() =~= Seq::<Step>::empty());
        assert(steps.last() == steps[0]);
        assert(spelled(steps.drop_last()) == Seq::<char>::empty());
        assert(body(steps.drop_last()) == Seq::<char>::empty());
        assert(spelled(steps) == then(spelled(steps.drop_last()), steps.last()));
        assert(body(steps) == body(steps.drop_last()) + tok(steps.last()));
        assert(spelled(steps) =~= then(Seq::empty(), steps[0]));
        assert(body(steps) =~= tok(steps[0]));
        if let Step::Name(name) = steps[0] {
            assert(seq!['.'] + name =~= tok(steps[0]));
        }
    } else if steps.len() > 1 {
        let before = steps.drop_last();
        assert(reader_steps(before)) by {
            assert forall|i: int| 0 <= i < before.len() implies (
            #[trigger] before[i] matches Step::Name(name) ==> reader_name(name)) by {
                assert(before[i] == steps[i]);
            }
        }
        lemma_spelled_body(before);
        assert(before[0] == steps[0]);
        lemma_body_front(before);
        lemma_tok_len(steps[0]);
        // What stands before is not empty, so the last step has a dot or a
        // bracket before it.
        if let Step::Name(first) = steps[0] {
            assert(spelled(before).len() > 0) by {
                assert(body(before) == tok(before[0]) + body(before.skip(1)));
                assert(seq!['.'] + spelled(before) == body(before));
                assert((seq!['.'] + spelled(before)).len() == body(before).len());
                lemma_tok_len(before[0]);
            }
        } else {
            assert(spelled(before) == body(before));
            assert(body(before).len() >= 2);
        }
        match steps.last() {
            Step::Name(name) => {
                assert(spelled(steps) == spelled(before) + seq!['.'] + name);
                assert(tok(steps.last()) == seq!['.'] + name);
            },
            other => {},
        }
        assert(spelled(steps) =~= spelled(before) + tok(steps.last()));
        assert(body(steps) =~= body(before) + tok(steps.last()));
        if steps[0] is Name {
            assert(seq!['.'] + spelled(steps) =~= (seq!['.'] + spelled(before)) + tok(
                steps.last(),
            ));
        }
    }
}

/// The first character of a path's text: a name's, or a bracket.
proof fn lemma_spelled_first(steps: Seq<Step>)
    requires
        reader_steps(steps),
        steps.len() > 0,
    ensures
        spelled(steps).len() > 0,
        steps[0] matches Step::Name(name) ==> spelled(steps)[0] == name[0],
        !(steps[0] is Name) ==> spelled(steps)[0] == '[',
{
    lemma_spelled_body(steps);
    lemma_body_front(steps);
    lemma_tok_len(steps[0]);
    assert(body(steps)[0] == tok(steps[0])[0]);
    if let Step::Name(name) = steps[0] {
        assert(body(steps)[1] == tok(steps[0])[1]);
        assert(tok(steps[0])[1] == name[0]);
        assert((seq!['.'] + spelled(steps)).len() == body(steps).len());
        assert(spelled(steps).len() > 0);
        assert((seq!['.'] + spelled(steps))[1] == spelled(steps)[0]);
    } else {
        assert(spelled(steps) == body(steps));
    }
}

/// The text of a path does not start with a `$`, which no column of a path's
/// own does either.
pub(in crate::yaral) proof fn lemma_spelled_not_dollar(steps: Seq<Step>)
    requires
        reader_steps(steps),
    ensures
        spelled(steps).len() > 0 ==> spelled(steps)[0] != '$',
{
    if steps.len() > 0 {
        lemma_spelled_first(steps);
        if let Step::Name(name) = steps[0] {
            assert(name_char(name[0]));
        }
    }
}

/// Two paths that are written alike have the same steps, where the reader
/// makes each.
pub(in crate::yaral) proof fn lemma_spelled_unique(a: Seq<Step>, b: Seq<Step>)
    requires
        reader_steps(a),
        reader_steps(b),
        spelled(a) == spelled(b),
    ensures
        a == b,
{
    lemma_spelled_body(a);
    lemma_spelled_body(b);
    if a.len() == 0 {
        if b.len() > 0 {
            lemma_tok_len(b[0]);
            lemma_body_front(b);
            assert(spelled(b).len() > 0);
        }
    } else if b.len() == 0 {
        lemma_tok_len(a[0]);
        lemma_body_front(a);
        assert(spelled(a).len() > 0);
    } else {
        lemma_body_front(a);
        lemma_body_front(b);
        lemma_tok_len(a[0]);
        lemma_tok_len(b[0]);
        if a[0] is Name && b[0] is Name {
            lemma_body_unique(a, b);
        } else if !(a[0] is Name) && !(b[0] is Name) {
            lemma_body_unique(a, b);
        } else if a[0] is Name {
            // A name's first character is one that no bracket is.
            let n = a[0]->Name_0;
            lemma_spelled_first(a);
            lemma_spelled_first(b);
            assert(spelled(a)[0] == n[0]);
            assert(spelled(a)[0] == body(b)[0]);
            assert(body(b)[0] == tok(b[0])[0]);
            assert(name_char(n[0]));
            assert(false);
        } else {
            let n = b[0]->Name_0;
            lemma_spelled_first(a);
            lemma_spelled_first(b);
            assert(spelled(b)[0] == n[0]);
            assert(spelled(b)[0] == body(a)[0]);
            assert(body(a)[0] == tok(a[0])[0]);
            assert(name_char(n[0]));
            assert(false);
        }
    }
}

/// Which element of a repeated field a step unnests is no part of its text.
proof fn lemma_written_not_unnested(steps: Seq<Said>)
    ensures
        written_as(steps.map_values(|step: Said| not_unnested(step))) == written_as(steps),
    decreases steps.len(),
{
    let m = steps.map_values(|step: Said| not_unnested(step));
    if steps.len() > 0 {
        lemma_written_not_unnested(steps.drop_last());
        assert(m.drop_last() =~= steps.drop_last().map_values(|step: Said| not_unnested(step)));
        assert(m.last() == not_unnested(steps.last()));
        match steps.last() {
            Said::Field(name, repeated) => {},
            _ => {},
        }
        assert(with_step(written_as(m.drop_last()), m.last()) == with_step(
            written_as(steps.drop_last()),
            steps.last(),
        ));
    }
}

/// Nor is whether the last field's elements are picked.
proof fn lemma_written_consumed(steps: Seq<Said>)
    ensures
        written_as(consumed(steps)) == written_as(steps),
{
    if steps.len() > 0 {
        let c = consumed(steps);
        assert(c.drop_last() =~= steps.drop_last());
        assert(c.last() == not_unnested(steps.last()));
        match steps.last() {
            Said::Field(name, repeated) => {},
            _ => {},
        }
    }
}

/// The text of a path's typed steps is the text of its steps as written.
pub(in crate::yaral) proof fn lemma_walked_text(root: Root, raw: Seq<Raw>)
    ensures
        written_as(walked(root, raw).steps) == spelled(raw.map_values(|step: Raw| step_of(step))),
    decreases raw.len(),
{
    let seen = raw.map_values(|step: Raw| step_of(step));
    if raw.len() > 0 {
        let before = raw.drop_last();
        lemma_walked_text(root, before);
        assert(seen.drop_last() =~= before.map_values(|step: Raw| step_of(step)));
        assert(seen.last() == step_of(raw.last()));
        let w = walked(root, before);
        let now = walked(root, raw);
        assert(now == walk_step(w, raw.last()));
        match raw.last() {
            Raw::Name(name) => {
                let pushed = now.steps;
                assert(pushed.drop_last() =~= w.steps);
            },
            Raw::Number(at) => {
                lemma_written_consumed(w.steps);
                let pushed = now.steps;
                assert(pushed.drop_last() =~= consumed(w.steps));
                let tail = seq!['['] + opentide_semantics::text::int_text(at as int) + seq![']'];
                assert(spelled(seen) =~= spelled(seen.drop_last()) + tail);
            },
            Raw::Key(key) => {
                let label = crate::yaral::spelled::has_member(w.at, "key"@)
                    && crate::yaral::spelled::ends_repeated(w.steps)
                    && crate::yaral::spelled::has_member(w.at, "value"@);
                let pushed = if label {
                    consumed(w.steps).push(Said::Label(key@))
                } else {
                    w.steps.push(Said::Key(key@))
                };
                lemma_written_not_unnested(pushed);
                lemma_written_consumed(w.steps);
                assert(pushed.drop_last() =~= if label {
                    consumed(w.steps)
                } else {
                    w.steps
                });
                assert(now.steps == pushed.map_values(|step: Said| not_unnested(step)));
            },
        }
    }
}

/// Steps with the same views are walked alike.
pub(in crate::yaral) proof fn lemma_walked_view(root: Root, a: Seq<Raw>, b: Seq<Raw>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> step_of(#[trigger] a[i]) == step_of(b[i]),
    ensures
        walked(root, a) == walked(root, b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_last().len() implies step_of(
            #[trigger] a.drop_last()[i],
        ) == step_of(b.drop_last()[i]) by {
            assert(a.drop_last()[i] == a[i]);
            assert(b.drop_last()[i] == b[i]);
        }
        lemma_walked_view(root, a.drop_last(), b.drop_last());
        let n = a.len() - 1;
        assert(step_of(a[n]) == step_of(b[n]));
        let w = walked(root, a.drop_last());
        assert(walk_step(w, a.last()) == walk_step(w, b.last())) by {
            match (a.last(), b.last()) {
                (Raw::Name(x), Raw::Name(y)) => {},
                (Raw::Key(x), Raw::Key(y)) => {},
                (Raw::Number(x), Raw::Number(y)) => {},
                _ => {},
            }
        }
    }
}

} // verus!
