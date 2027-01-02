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
//! Verus: proved in #5246

#[cfg(verus_keep_ghost)]
mod above;
#[cfg(verus_keep_ghost)]
mod aboved;
mod absent;
#[cfg(verus_keep_ghost)]
mod absent_all;
#[cfg(verus_keep_ghost)]
mod absent_rows;
#[cfg(verus_keep_ghost)]
mod absently;
mod aggs;
#[cfg(verus_keep_ghost)]
mod aggs_read;
#[cfg(verus_keep_ghost)]
mod allowed;
#[cfg(verus_keep_ghost)]
mod alone;
#[cfg(verus_keep_ghost)]
mod answers;
mod apart;
mod arrays;
#[cfg(verus_keep_ghost)]
mod beside;
mod boxed;
mod boxes;
#[cfg(verus_keep_ghost)]
mod by_pivot;
#[cfg(verus_keep_ghost)]
mod by_window;
mod captures;
mod carried;
mod catalogue;
mod chained;
#[cfg(verus_keep_ghost)]
mod chosen;
mod clauses;
mod coded;
mod columns;
mod compare;
#[cfg(verus_keep_ghost)]
mod conditions;
#[cfg(verus_keep_ghost)]
mod counts;
mod dates;
#[cfg(verus_keep_ghost)]
mod depths;
mod each;
#[cfg(verus_keep_ghost)]
mod ended;
#[cfg(verus_keep_ghost)]
mod entire;
#[cfg(verus_keep_ghost)]
mod event_row;
#[cfg(verus_keep_ghost)]
mod event_rows;
#[cfg(verus_keep_ghost)]
mod example;
mod exists;
mod expr;
#[cfg(verus_keep_ghost)]
mod fed;
mod fields;
#[cfg(verus_keep_ghost)]
mod fits;
#[cfg(verus_keep_ghost)]
mod found;
#[cfg(verus_keep_ghost)]
mod found_events;
#[cfg(verus_keep_ghost)]
mod found_groups;
#[cfg(verus_keep_ghost)]
mod free;
mod funcs;
mod gathering;
mod given;
#[cfg(verus_keep_ghost)]
mod group_row;
#[cfg(verus_keep_ghost)]
mod grouped;
#[cfg(verus_keep_ghost)]
mod grouping;
#[cfg(verus_keep_ghost)]
mod handing;
mod having;
#[cfg(verus_keep_ghost)]
mod headed;
#[cfg(verus_keep_ghost)]
mod joined_answers;
#[cfg(verus_keep_ghost)]
mod joined_example;
#[cfg(verus_keep_ghost)]
mod joined_fed;
#[cfg(verus_keep_ghost)]
mod joined_grouped;
#[cfg(verus_keep_ghost)]
mod joined_met;
mod joins;
#[cfg(verus_keep_ghost)]
mod joint;
#[cfg(verus_keep_ghost)]
mod kept_once;
#[cfg(verus_keep_ghost)]
mod keyed;
mod kinds;
#[cfg(verus_keep_ghost)]
mod lacked;
#[cfg(verus_keep_ghost)]
mod laid;
#[cfg(verus_keep_ghost)]
mod laid_fits;
#[cfg(verus_keep_ghost)]
mod laid_lines;
#[cfg(verus_keep_ghost)]
mod laid_right;
#[cfg(verus_keep_ghost)]
mod left_so;
#[cfg(verus_keep_ghost)]
mod lefts;
mod letters;
#[cfg(verus_keep_ghost)]
mod lines;
#[cfg(verus_keep_ghost)]
mod linked;
mod listed;
mod lists;
#[cfg(verus_keep_ghost)]
mod lone;
#[cfg(verus_keep_ghost)]
mod lone_above;
#[cfg(verus_keep_ghost)]
mod lone_answers;
#[cfg(verus_keep_ghost)]
mod lone_example;
#[cfg(verus_keep_ghost)]
mod lone_fed;
#[cfg(verus_keep_ghost)]
mod lone_free;
#[cfg(verus_keep_ghost)]
mod lone_grouped;
#[cfg(verus_keep_ghost)]
mod lone_met;
#[cfg(verus_keep_ghost)]
mod lone_rule;
#[cfg(verus_keep_ghost)]
mod marked;
#[cfg(verus_keep_ghost)]
mod match_held;
#[cfg(verus_keep_ghost)]
mod matched;
mod math;
#[cfg(verus_keep_ghost)]
pub mod meaning;
#[cfg(verus_keep_ghost)]
mod medians;
#[cfg(verus_keep_ghost)]
mod members;
mod named;
mod needs;
mod nested;
#[cfg(verus_keep_ghost)]
mod node_rows;
mod numbers;
#[cfg(verus_keep_ghost)]
mod opened;
#[cfg(verus_keep_ghost)]
mod ordinary;
mod overlapped;
#[cfg(verus_keep_ghost)]
mod own;
#[cfg(verus_keep_ghost)]
mod own_ends;
#[cfg(verus_keep_ghost)]
mod own_rows;
#[cfg(verus_keep_ghost)]
mod page;
mod paired;
#[cfg(verus_keep_ghost)]
mod partly;
mod parts;
mod patterns;
mod picks;
mod plans;
mod quantify;
mod query;
mod read_rows;
#[cfg(verus_keep_ghost)]
mod read_vars;
mod readings;
mod relaid;
#[cfg(verus_keep_ghost)]
mod returned;
#[cfg(verus_keep_ghost)]
mod row_keys;
#[cfg(verus_keep_ghost)]
mod rule_asked;
#[cfg(verus_keep_ghost)]
mod rule_met;
#[cfg(verus_keep_ghost)]
mod ruled;
mod setup;
mod several;
mod shape;
#[cfg(verus_keep_ghost)]
mod shown;
#[cfg(verus_keep_ghost)]
mod shows;
#[cfg(verus_keep_ghost)]
mod sifted;
#[cfg(verus_keep_ghost)]
mod single;
mod sliding;
mod sorting;
#[cfg(verus_keep_ghost)]
mod sourced;
#[cfg(verus_keep_ghost)]
mod spans;
#[cfg(verus_keep_ghost)]
mod spelled;
mod stamps;
#[cfg(verus_keep_ghost)]
mod started;
#[cfg(verus_keep_ghost)]
mod steps;
#[cfg(verus_keep_ghost)]
mod stood;
mod tail;
#[cfg(verus_keep_ghost)]
mod tied;
mod times;
#[cfg(verus_keep_ghost)]
mod together;
#[cfg(verus_keep_ghost)]
mod totalled;
#[cfg(verus_keep_ghost)]
mod totals;
mod trims;
#[cfg(verus_keep_ghost)]
mod uncounted;
#[cfg(verus_keep_ghost)]
mod unnested;
mod variables;
#[cfg(verus_keep_ghost)]
mod whole;
#[cfg(verus_keep_ghost)]
mod windowed;
mod windows;
mod words;
#[cfg(verus_keep_ghost)]
mod zero;
#[cfg(verus_keep_ghost)]
mod zeroed;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_yaral::reading::{self, Change, File, Query};
use vstd::prelude::*;

use kinds::Typed;
use named::{Named, Names};
use query::Stage;

#[cfg(verus_keep_ghost)]
use answers::{
    answers_file, asks_nothing, file_of, has_read_nothing, is_stage_of, lemma_blank,
    lemma_main_says, names_of, the_profile,
};
#[cfg(verus_keep_ghost)]
use fits::{input_from, input_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{json as formal, module as means, value::Value as MeansValue};
#[cfg(verus_keep_ghost)]
use steps::is_step;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, says_term};

use crate::form::{Aggregate, Argument, Boxed, Plan, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session};
use crate::words::BoxRows;

verus! {

/// How deep in an expression a lowering goes. A module may nest 400 deep, and
/// past this a part is a box.
pub(super) const NEST: u32 = 10;

} // verus!

/// The profile, read once.
///
/// # Errors
///
/// What is wrong with its text, which the census test holds to nothing.
// unproved(library): std reads a profile when it is first asked for
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Ok(p) ==> the_profile() == Some(*p),
        r is Err ==> the_profile() is None,
)]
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
    /// The inputs that have it, in the order the query gives it to them, but
    /// those that may have no event last.
    inputs: Vec<usize>,
    /// The condition that gave it to each of them.
    by: BTreeMap<usize, usize>,
    /// Whether a function makes it, so that its zero value is not dropped.
    made: bool,
    /// The zero value of the field that it or an equal variable is, where a test
    /// can name it.
    zero: Option<fields::Zero>,
    /// Its type. Of several, the first of [`Typed`]: the order of the lines has
    /// no meaning.
    typed: Option<Typed>,
    /// Whether only events that may be absent have it, and a definition of it can
    /// have a value without them, which something reads.
    apart: bool,
}

/// A field that `match` groups by.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Matched {
    /// Its event variable, or `""`.
    of: String,
    /// Its path.
    path: String,
    /// The column of the groups that has its value.
    column: String,
}

/// One query at work: a rule, a search, or a stage of one.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Lowering<'a, 'q> {
    session: Session<'q>,
    profile: &'static Profile,
    /// Whether it is Search, where comparisons of text may ignore case and
    /// there is no zero filter.
    search: bool,
    inputs: Vec<fields::Input>,
    placeholders: Named<Placeholder>,
    /// The stages before this one.
    stages: &'a Named<Stage>,
    /// The outcome names, and the types of those lowered so far.
    outcomes: Names,
    defined: Named<Typed>,
    /// The inputs a detection may have no event of.
    optional: BTreeSet<usize>,
    /// What `setup` does to the graph that an input reads.
    setup: Vec<(usize, &'a Change)>,
    /// Whether the result has a row for each event, with its outcomes, and no
    /// groups.
    rows: bool,
    /// The names `match` groups by.
    keys: Names,
    /// Whether it is a named stage, whose rows a later one reads.
    staged: bool,
    /// The fields `match` groups by.
    matched: Vec<Matched>,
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

#[verus_verify]
impl<'a, 'q> Lowering<'a, 'q> {
    /// One that has read nothing.
    #[verus_spec(r =>
        ensures
            has_read_nothing(r),
            r.session == session,
            r.search == search,
            r.profile == profile,
            r.stages == stages,
    )]
    fn new(
        session: Session<'q>,
        profile: &'static Profile,
        search: bool,
        stages: &'a Named<Stage>,
    ) -> Self {
        Self {
            session,
            profile,
            search,
            inputs: Vec::new(),
            placeholders: Named::default(),
            outcomes: Names::none(),
            defined: Named::default(),
            stages,
            optional: BTreeSet::new(),
            setup: Vec::new(),
            rows: false,
            keys: Names::none(),
            staged: false,
            matched: Vec::new(),
            aggregating: None,
            made: 0,
            counts: Vec::new(),
            quantified: None,
        }
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The input of an event variable, a table (`%name`) or `""`, the bare
    /// fields.
    #[verus_spec(r =>
        ensures
            match r {
                Some(i) => input_of(*self, name@) == Some(i as int) && i < self.inputs@.len(),
                None => input_of(*self, name@) is None,
            },
    )]
    fn input_named(&self, name: &str) -> Option<usize> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                input_of(*self, name@) == input_from(self.inputs@, name@, i as int),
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

/// What a text says.
// unproved(library): the parser makes a `rowan` tree, and `opentide_yaral::reading` reads it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(file) => file_of(query@) == Some(file),
            Err(why) => file_of(query@) is None && why is Syntax,
        },
)]
fn parsed(query: &str) -> Result<File, Refused> {
    let (root, error) = opentide_yaral::tree_and_first_error(query);
    match error {
        Some(((start, end), says)) => Err(Refused::Syntax(Some(ByteSpan::new(start, end)), says)),
        None => Ok(reading::read(root)),
    }
}

/// The module of a rule or a search.
///
/// # Errors
///
/// When the text does not parse, has no query, or is too long.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> match why {
            Refused::Long => true,
            // Also where the profile does not read, which a test keeps from happening.
            Refused::Empty => the_profile() is None || (file_of(query@) matches Some(file)
                && asks_nothing(file)),
            _ => file_of(query@) is None,
        },
        r matches Ok(it) ==> file_of(query@) matches Some(file) && !asks_nothing(file) && (
        it.as_drafted && it.unread@.len() == 0 ==> answers_file(it.module@, query@, file, it.large@)),
)]
pub fn lower(query: &str) -> Result<Lowered, Refused> {
    let Ok(profile) = profile() else {
        return Err(Refused::Empty);
    };
    let file = parsed(query)?;
    proof! { lemma_blank(file); }
    let session = Session::new(profile, query);
    let (main, session) = match &file.search {
        None if file.rules.is_empty() => return Err(Refused::Empty),
        None if file.rules.len() == 1 => {
            let stages: Named<Stage> = Named::default();
            let parts = &file.rules[0];
            if query::is_empty(parts) {
                return Err(Refused::Empty);
            }
            let mut l = Lowering::new(session, profile, false, &stages);
            let main = query::assemble(&mut l, parts).0;
            (main, l.session)
        }
        Some(search) if file.rules.is_empty() => {
            if plans::twice(&stage_names(&search.stages)) {
                // `$name` of a later stage, or of the query, would name either.
                let main = whole("yaral.stage", "two stages of one name", query.len());
                (main, session)
            } else {
                let (session, stages) = staged(session, profile, &search.stages);
                let parts = &search.query;
                if query::is_empty(parts) {
                    return Err(Refused::Empty);
                }
                let mut l = Lowering::new(session, profile, true, &stages);
                let main = query::assemble(&mut l, parts).0;
                (main, l.session)
            }
        }
        // Several rules, or a rule with a search beside it, are not one query.
        _ => (whole("yaral", query, query.len()), session),
    };
    proof_decl! {
        let ghost (plans, plan, large) = (session.named(), main.formal(), session.large());
    }
    let r = session.finish_boxing(main);
    proof! {
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 {
            lemma_main_says(r->Ok_0.module@, plans, plan, query@, file, large);
        }
    }
    r
}

/// The names of the stages of a search.
#[verus_spec(r =>
    ensures
        r@.map_values(|n: String| n@) == names_of(stages@).map_values(|n: String| n@),
)]
fn stage_names(stages: &[(String, Query)]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stages@.len(),
            names@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == stages@[k].0@,
        decreases stages@.len() - i,
    ))]
    while i < stages.len() {
        names.push(stages[i].0.clone());
        i += 1;
    }
    proof! {
        assert(names@.map_values(|n: String| n@) =~= names_of(stages@).map_values(|n: String| n@));
    }
    names
}

/// The stages of a search, each a plan of the module that is called `stage::` and its name.
#[verus_spec(r =>
    ensures
        forall|name: Seq<char>| (#[trigger] r.1.at(name) is Some) == is_stage_of(of@, name),
)]
fn staged<'q>(
    session: Session<'q>,
    profile: &'static Profile,
    of: &[(String, Query)],
) -> (Session<'q>, Named<Stage>) {
    let mut session = session;
    let mut stages: Named<Stage> = Named::default();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|name: Seq<char>| (#[trigger] stages.at(name) is Some) == is_stage_of(of@.take(i as int), name),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost had = stages; }
        let (name, parts) = &of[i];
        let mut lowering = Lowering::new(session, profile, true, &stages);
        lowering.staged = true;
        let (plan, made) = query::assemble(&mut lowering, parts);
        session = lowering.session;
        let at = parts.at;
        session.stage(at);
        let plan = plan.at(session.place(at), session.via());
        let mut called = "stage::".to_owned();
        called.push_str(name.as_str());
        session.plan(called.as_str(), plan, false);
        stages.insert(name.clone(), made);
        proof! {
            let (was, now) = (of@.take(i as int), of@.take(i + 1));
            assert(now =~= was.push(of@[i as int]));
            assert forall|x: Seq<char>| (#[trigger] stages.at(x) is Some) == is_stage_of(now, x) by {
                assert(now[i as int].0@ == name@);
                assert(had.at(x) is Some == is_stage_of(was, x));
                if is_stage_of(was, x) {
                    let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k]).0@ == x;
                    assert(now[k].0@ == x);
                }
                if is_stage_of(now, x) && x != name@ {
                    let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k]).0@ == x;
                    assert(was[k].0@ == x);
                }
            }
        }
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    (session, stages)
}

/// The box a whole text of `length` bytes is, with what it says of it.
#[verus_spec(r =>
    ensures
        is_whole_box(r.formal(), name@, says@),
)]
fn whole(name: &str, says: &str, length: usize) -> Plan {
    let said = Term::text(says);
    proof_decl! { let ghost told = said; }
    let args = vec![Argument::Of(said)];
    let of = Boxed::new(name, Why::Unsupported, args);
    proof_decl! { let ghost boxed = of; }
    let made = Plan::boxed(of, Vec::new(), BoxRows::Any);
    proof_decl! { let ghost node = made.formal(); }
    let r = made.at(
        ByteSpan {
            start: 0,
            end: length,
        },
        &[],
    );
    proof! {
        let members = boxed.says().insert(1, ("inputs"@, each(Seq::<Plan>::empty()))).push(
            ("rows"@, BoxRows::Any.formal()),
        );
        assert(each(Seq::<Plan>::empty()) =~= each::<Plan>(Seq::empty()));
        assert(is_node(node, "box"@, members));
        assert(is_step(r.formal(), "box"@, members));
        assert(boxed.args@ =~= seq![Argument::Of(told)]);
        assert(plainly(told.formal()));
    }
    r
}

verus! {

/// Whether a plan is the box of a whole text: one of that name, of nothing here, whose one
/// argument is the text that it says, over no input.
spec fn is_whole_box(j: formal::Json, name: Seq<char>, says: Seq<char>) -> bool {
    exists|of: Boxed, said: Term|
        #![trigger is_step(j, "box"@, of.says().insert(1, ("inputs"@, each(Seq::<Plan>::empty()))).push(("rows"@, BoxRows::Any.formal()))), plainly(said.formal())]
        {
            &&& of.name@ == name
            &&& of.why == Why::Unsupported
            &&& of.args@ == seq![Argument::Of(said)]
            &&& of.reads is None && of.same_answer is None && of.on_failure is None
            &&& forall|x: means::Term| #[trigger]
                says_term(said.formal(), x) ==> x == means::Term::Const(MeansValue::Str(says))
            &&& is_step(
                j,
                "box"@,
                of.says().insert(1, ("inputs"@, each(Seq::<Plan>::empty()))).push(
                    ("rows"@, BoxRows::Any.formal()),
                ),
            )
            &&& plainly(said.formal())
        }
}

} // verus!
