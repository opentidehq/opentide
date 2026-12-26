//! YARA-L 2.0 (Google Security Operations rules and searches), lowered as its
//! profile writes it (`data/catalogs/yaral/mir/`).
//!
//! The module's `main` is the query text: the events section as each event
//! variable's input (absent fields as zero values, repeated fields unnested),
//! the joins between them, `match` as a group, and `condition` as a filter
//! above it. A rule's schedule is not in it.
//!
//! What the query says is read from the plain tree of [`opentide_yaral::reading`].
//!
//! Verus: pending #5246

mod aggs;
mod boxes;
mod clauses;
mod compare;
mod exists;
mod expr;
mod fields;
mod funcs;
mod kinds;
#[cfg(verus_keep_ghost)]
mod meaning;
mod plans;
mod query;
mod setup;
mod shape;
mod stands;
mod tail;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_yaral::reading::{self, Call, Change, File, Kind, Operator, Part, Write};
use vstd::prelude::*;

use kinds::Typed;
use query::Stage;

use crate::form::{Aggregate, Argument, Boxed, Plan, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session};
use crate::words::BoxRows;

/// How deep in an expression a lowering goes. A module may nest 400 deep, and
/// past this a part is a box.
pub(super) const NEST: u32 = 10;

/// The profile, read once.
///
/// # Errors
///
/// What is wrong with its text, which the census test holds to nothing.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
        Profile::read(&[
            opentide_dataset::text!("data/catalogs/yaral/mir/profile.toml"),
            opentide_dataset::text!("data/catalogs/yaral/mir/functions.toml"),
        ])
    });
    PROFILE.as_ref()
}

/// Where the parts of an expression are read from.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Ctx {
    /// Below the joins, on one input.
    Below(usize),
    /// In the `where` of the join that adds an input.
    Where { right: usize },
    /// Above the joins.
    Above,
    /// Above the group: keys, aggregates and outcomes.
    Grouped,
}

/// A placeholder variable of `events`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
pub(super) struct Placeholder {
    /// The inputs that bind it, in the order the query does.
    inputs: Vec<usize>,
    /// Whether a function made it, so that its zero value is not dropped.
    made: bool,
    /// The zero value of what binds it, where a test can name it.
    zero: Option<fields::Zero>,
    /// Its type, once something binds it.
    typed: Option<Typed>,
}

/// One query at work: a rule, a search, or a stage of one.
#[verus_verify]
pub(super) struct Lowering<'a, 'q> {
    session: &'a mut Session<'q>,
    profile: &'static Profile,
    /// Whether it is Search, where comparisons of text may ignore case and
    /// there is no zero filter.
    search: bool,
    inputs: Vec<fields::Input>,
    placeholders: BTreeMap<String, Placeholder>,
    /// The stages before this one.
    stages: &'a BTreeMap<String, Stage>,
    /// The outcome names, and the types of those lowered so far.
    outcomes: BTreeSet<String>,
    defined: BTreeMap<String, Typed>,
    /// The inputs a detection may have no event of.
    optional: BTreeSet<usize>,
    /// What `setup` does to the graph that an input reads.
    setup: Vec<(usize, &'a Change)>,
    /// Whether the result has a row for each event, with its outcomes, and no
    /// groups.
    rows: bool,
    /// The names `match` groups by.
    keys: BTreeSet<String>,
    /// The aggregates of the outcome being lowered, when it has any.
    aggregating: Option<Vec<Aggregate>>,
    /// How many columns this has named for itself.
    made: usize,
    /// The counts `condition` reads, by the variable counted.
    counts: Vec<(String, Aggregate)>,
    /// Where the `any` or `all` of a path stands, and the element that stands
    /// for the path.
    quantified: Option<(ByteSpan, Term)>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Lowering<'_, '_> {
    /// The text the reading is of.
    pub(super) closed spec fn text_read(self) -> Seq<char> {
        self.session.read_text()
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_, '_> {
    /// The input of an event variable, a table (`%name`) or `""`, the bare
    /// fields.
    #[verus_spec(r =>
        ensures
            match r {
                Some(i) => i < self.inputs@.len() && self.inputs@[i as int].var@ == name@,
                None => forall|i: int|
                    0 <= i < self.inputs@.len() ==> (#[trigger] self.inputs@[i]).var@ != name@,
            },
    )]
    fn input_named(&self, name: &str) -> Option<usize> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.inputs@[k]).var@ != name@,
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            if self.inputs[i].var.as_str() == name {
                return Some(i);
            }
            i += 1;
        }
        None
    }
}

impl<'a, 'q> Lowering<'a, 'q> {
    fn new(
        session: &'a mut Session<'q>,
        search: bool,
        stages: &'a BTreeMap<String, Stage>,
    ) -> Self {
        let profile = session.profile;
        Self {
            session,
            profile,
            search,
            inputs: Vec::new(),
            placeholders: BTreeMap::new(),
            outcomes: BTreeSet::new(),
            defined: BTreeMap::new(),
            stages,
            optional: BTreeSet::new(),
            setup: Vec::new(),
            rows: false,
            keys: BTreeSet::new(),
            aggregating: None,
            made: 0,
            counts: Vec::new(),
            quantified: None,
        }
    }
}

/// A part and the parts in it: each before what is in it, in the query's order.
///
/// The names of arguments and the variables of fields' paths are no parts of
/// their own, and a column right under `in` is left out: `in` reads the column,
/// not a row of its table. A loop, as a chain of `and` may be of any length.
#[verus_spec(r =>
    ensures
        r@.map_values(|p: &Part| *p) == meaning::pre_order(*part),
)]
#[expect(clippy::while_let_loop, reason = "the prover takes no while let")]
pub(super) fn walk(part: &Part) -> Vec<&Part> {
    let mut todo = vec![part];
    let mut out: Vec<&Part> = Vec::new();
    proof! {
        assert(out@.map_values(|p: &Part| *p) =~= Seq::<Part>::empty());
        assert(todo@.drop_last() =~= Seq::<&Part>::empty());
        assert(pending(todo@.drop_last()) =~= Seq::<Part>::empty());
        assert(Seq::<Part>::empty() + pending(todo@) =~= meaning::pre_order(*part));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.map_values(|p: &Part| *p) + pending(todo@) == meaning::pre_order(*part),
        ensures
            todo@.len() == 0,
        decreases
            meaning::pre_order(*part).len() - out@.len(),
    ))]
    loop {
        proof_decl! { let ghost (waiting, taken) = (todo@, out@); }
        let Some(one) = todo.pop() else {
            break;
        };
        out.push(one);
        proof_decl! { let ghost rest = todo@; }
        under(one, &mut todo);
        proof! {
            let all = meaning::pre_order(*part);
            let had = taken.map_values(|p: &Part| *p);
            let has = out@.map_values(|p: &Part| *p);
            assert(waiting.drop_last() =~= rest);
            assert(has =~= had + seq![*one]);
            assert(has + pending(todo@) =~= had + (seq![*one] + pending(todo@)));
            assert(had + pending(waiting) =~= had + (meaning::pre_order(*one) + pending(rest)));
            assert((had + pending(waiting)).len() == all.len());
        }
    }
    proof! { assert(out@.map_values(|p: &Part| *p) + pending(todo@) =~= out@.map_values(|p: &Part| *p)); }
    out
}

/// Puts the parts right under a part where [`walk`] takes them next, the first
/// of them first.
#[verus_spec(
    ensures
        seq![*part] + pending(final(out)@) == meaning::pre_order(*part) + pending(old(out)@),
)]
fn under<'p>(part: &'p Part, out: &mut Vec<&'p Part>) {
    match &part.is {
        Kind::And(of)
        | Kind::Or(of)
        | Kind::If(of)
        | Kind::Of(_, of)
        | Kind::Array(of)
        | Kind::Broken(of)
        | Kind::Deep(of, _) => later(of, out),
        Kind::Not(of) | Kind::Minus(of) | Kind::Each(_, of) => next(of, out),
        Kind::Compare(left, _, right, _) => {
            next(right, out);
            next(left, out);
        }
        Kind::In(left, _, right, _) => {
            // The parser takes no parentheses on the right.
            if !matches!(right.is, Kind::Column(..)) {
                next(right, out);
            }
            proof_decl! { let ghost middle = out@; }
            // `(%t.c) in %l`: a column in parentheses is not right under `in`.
            // What is right under it begins where it does.
            if !(matches!(left.is, Kind::Column(..)) && left.at.start == part.at.start) {
                next(left, out);
            }
            proof! {
                let first = if left.is is Column && left.at.start == part.at.start {
                    Seq::<Part>::empty()
                } else {
                    meaning::pre_order(**left)
                };
                let second = if right.is is Column {
                    Seq::<Part>::empty()
                } else {
                    meaning::pre_order(**right)
                };
                assert(pending(middle) =~= second + pending(old(out)@));
                assert(pending(out@) =~= first + pending(middle));
                assert(pending(out@) =~= (first + second) + pending(old(out)@));
            }
        }
        Kind::Math(first, rest) => {
            after_operators(rest, out);
            next(first, out);
        }
        Kind::Call(Call { args, .. }) | Kind::Write(Write { args, .. }) => values(args, out),
        Kind::Field(_)
        | Kind::Column(..)
        | Kind::Variable(_)
        | Kind::Count(_)
        | Kind::Bound(_)
        | Kind::Word(_)
        | Kind::List(_)
        | Kind::Text(_)
        | Kind::Regex(_)
        | Kind::Int(_)
        | Kind::Real(_)
        | Kind::Duration(_)
        | Kind::Bool(_) => {}
    }
    proof! {
        assert(seq![*part] + pending(out@) =~= meaning::pre_order(*part) + pending(old(out)@));
    }
}

/// Puts one part where [`walk`] takes it next.
#[verus_spec(
    ensures
        pending(final(out)@) == meaning::pre_order(*part) + pending(old(out)@),
)]
fn next<'p>(part: &'p Part, out: &mut Vec<&'p Part>) {
    out.push(part);
    proof! { assert(out@.drop_last() =~= old(out)@); }
}

/// Puts parts where [`walk`] takes them next, the first of them first.
#[verus_spec(
    ensures
        pending(final(out)@) == meaning::walks(of@) + pending(old(out)@),
)]
fn later<'p>(of: &'p [Part], out: &mut Vec<&'p Part>) {
    let mut i = of.len();
    proof! { assert(of@.take(i as int) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            meaning::walks(of@.take(i as int)) + pending(out@) == meaning::walks(of@)
                + pending(old(out)@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof_decl! { let ghost before = out@; }
        next(&of[i], out);
        proof! {
            let had = of@.take(i + 1);
            assert(had.drop_last() =~= of@.take(i as int));
            assert(meaning::walks(of@.take(i as int)) + pending(out@) =~= meaning::walks(had)
                + pending(before));
        }
    }
    proof! {
        assert(of@.take(0) =~= Seq::<Part>::empty());
        assert(meaning::walks(of@.take(0)) + pending(out@) =~= pending(out@));
    }
}

/// The same of what follows the operators of arithmetic.
#[verus_spec(
    ensures
        pending(final(out)@) == meaning::walks_after(of@) + pending(old(out)@),
)]
fn after_operators<'p>(of: &'p [(Operator, Part)], out: &mut Vec<&'p Part>) {
    let mut i = of.len();
    proof! { assert(of@.take(i as int) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            meaning::walks_after(of@.take(i as int)) + pending(out@) == meaning::walks_after(of@)
                + pending(old(out)@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof_decl! { let ghost before = out@; }
        next(&of[i].1, out);
        proof! {
            let had = of@.take(i + 1);
            assert(had.drop_last() =~= of@.take(i as int));
            assert(meaning::walks_after(of@.take(i as int)) + pending(out@)
                =~= meaning::walks_after(had) + pending(before));
        }
    }
    proof! {
        assert(of@.take(0) =~= Seq::<(Operator, Part)>::empty());
        assert(meaning::walks_after(of@.take(0)) + pending(out@) =~= pending(out@));
    }
}

/// Puts the values of a call's arguments where [`walk`] takes them next.
#[verus_spec(
    ensures
        pending(final(out)@) == meaning::walks_values(args@) + pending(old(out)@),
)]
fn values<'p>(args: &'p [reading::Argument], out: &mut Vec<&'p Part>) {
    let mut i = args.len();
    proof! { assert(args@.take(i as int) =~= args@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            meaning::walks_values(args@.take(i as int)) + pending(out@) == meaning::walks_values(
                args@,
            ) + pending(old(out)@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof_decl! { let ghost before = out@; }
        if let Some(value) = &args[i].value {
            next(value, out);
        }
        proof! {
            let had = args@.take(i + 1);
            assert(had.drop_last() =~= args@.take(i as int));
            assert(meaning::walks_values(args@.take(i as int)) + pending(out@)
                =~= meaning::walks_values(had) + pending(before));
        }
    }
    proof! {
        assert(args@.take(0) =~= Seq::<reading::Argument>::empty());
        assert(meaning::walks_values(args@.take(0)) + pending(out@) =~= pending(out@));
    }
}

verus! {

/// What [`walk`] has yet to give: the part it takes next is the last one.
spec fn pending(todo: Seq<&Part>) -> Seq<Part>
    decreases todo.len(),
{
    if todo.len() == 0 {
        Seq::empty()
    } else {
        meaning::pre_order(*todo.last()) + pending(todo.drop_last())
    }
}

} // verus!

/// The module of a rule or a search.
///
/// # Errors
///
/// When the text does not parse, has no query, or is too long.
// unproved(pending #5246)
pub fn lower(query: &str) -> Result<Lowered, Refused> {
    let Ok(profile) = profile() else {
        return Err(Refused::Empty);
    };
    let (root, error) = opentide_yaral::tree_and_first_error(query);
    if let Some(((start, end), says)) = error {
        return Err(Refused::Syntax(Some(ByteSpan::new(start, end)), says));
    }
    let File { rules, search } = reading::read(root);
    let mut session = Session::new(profile, query);
    let mut stages: BTreeMap<String, Stage> = BTreeMap::new();
    let main = match (rules.as_slice(), &search) {
        ([], None) => return Err(Refused::Empty),
        // `$name` of a later stage, or of the query, would name either.
        ([], Some(search)) if plans::twice(search.stages.iter().map(|(name, _)| name.clone())) => {
            whole("yaral.stage", "two stages of one name", query.len())
        }
        ([parts], None) => {
            if query::is_empty(parts) {
                return Err(Refused::Empty);
            }
            query::assemble(&mut Lowering::new(&mut session, false, &stages), parts).0
        }
        ([], Some(search)) => {
            for (name, parts) in &search.stages {
                let mut lowering = Lowering::new(&mut session, true, &stages);
                let (plan, made) = query::assemble(&mut lowering, parts);
                let at = parts.at;
                session.stage(at);
                let plan = plan.at(session.place(at), session.via());
                session.plan(&format!("stage::{name}"), plan, false);
                stages.insert(name.clone(), made);
            }
            let parts = &search.query;
            if query::is_empty(parts) {
                return Err(Refused::Empty);
            }
            query::assemble(&mut Lowering::new(&mut session, true, &stages), parts).0
        }
        // Several rules, or a rule with a search beside it, are not one query.
        _ => whole("yaral", query, query.len()),
    };
    session.finish_boxing(main)
}

/// The box a whole text of `length` bytes is, with what it says of it.
// unproved(pending #5246)
fn whole(name: &str, says: &str, length: usize) -> Plan {
    let of = Boxed::new(name, Why::Unsupported, vec![Argument::Of(Term::text(says))]);
    Plan::boxed(of, Vec::new(), BoxRows::Any).at(ByteSpan::new(0, length), &[])
}
