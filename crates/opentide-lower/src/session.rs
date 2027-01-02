//! One lowering at work: the draft a language's code fills in, and what of the
//! query it has to account for.
//!
//! What is proved is the last step: a module that was not given up has the plans
//! it was given, each read as its lowering wrote it, and what was left out of it
//! is said.

use std::fmt;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Checked, Kind as Is, Problem};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

use crate::alert::Alert;
#[cfg(verus_keep_ghost)]
use crate::alert::{lemma_rule_around, meaning::is_alert};
use crate::form::{
    Argument, Boxed, Json, Limit, Plan, Unknown, Value, Via, Why, copy, list, object, put, text,
};
#[cfg(verus_keep_ghost)]
use crate::made::{
    cut_members, cuts_of, each, each_its_name, lemma_absent, lemma_after, lemma_cuts_names,
    lemma_each_read, lemma_form_is_object, lemma_json, lemma_module, lemma_module_alert,
    lemma_module_cuts, lemma_module_names, lemma_module_once, lemma_there, listed, members_of,
    module_says, nodes::is_node, says_some, written,
};
use crate::mend::mended;
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
use crate::seal::{Broken, Connective, Guide, Outline, Shape, seal};
use crate::unread::boxing;
#[cfg(verus_keep_ghost)]
use crate::unread::{boxed, boxed_all};
use crate::words::BoxRows;

/// How deep a plan may nest before the rest of it gets a plan of its own. A
/// module may nest 64 deep, and an expression needs most of that.
#[verus_verify]
const DEEP: usize = 16;

/// What a lowering leaves out of its module, and why that changes no alert.
#[verus_verify]
// It holds a `&'static str`, which Verus gives no `Clone` spec; no proof clones one.
#[cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeftOut {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// Why it is not in the module.
    pub because: &'static str,
}

/// A query as a module.
#[verus_verify]
pub struct Lowered {
    /// The module, well formed.
    pub module: Checked,
    /// What it does not have of the query.
    pub left_out: Vec<LeftOut>,
    /// Why the whole query is one box, where it is: a lowering whose draft
    /// did not keep the query, which is a bug here and never the query's.
    pub gave_up: Option<String>,
    /// What each stage broke that is a box because a module can't say it: a
    /// column without a name, say. The box has the stage's text, so nothing is
    /// lost. No query of a real corpus has one.
    pub mended: Vec<String>,
    /// Whether the module is the draft that the lowering made, as it made it:
    /// what is proved of a lowering is said of such a module.
    pub as_drafted: bool,
    /// Regular expressions of the query that a module does not read: the first of
    /// each part that has one, which is a box.
    pub unread: Vec<String>,
    /// Where the lowering made a box of an expression or a table for its size:
    /// what a module has no room for. What is proved of a module is said of one
    /// with none.
    pub large: Vec<ByteSpan>,
    /// Where the module has what holds for most rows alone: the language goes by the type
    /// that a value has in a row, and a module does not keep it (SPL's
    /// `coalesce(a, "5") = b`, and `(a+b)/2`, as `a+b` may be a text). What is proved of a module is said of one with none.
    pub guessed: Vec<ByteSpan>,
}

#[verus_verify]
impl Lowered {
    /// The module with the rule around the query, checked again. It is this one but
    /// for its alert level, which is the rule's.
    ///
    /// # Errors
    ///
    /// Why the module cannot say it.
    #[verus_spec(r =>
        ensures
            r matches Ok(it) ==> it@ == (means::Module { alert: it@.alert, ..self.module@ }),
            r matches Ok(it) ==> it@.alert matches Some(rule) && is_alert(alert, rule),
    )]
    pub fn with_alert(&self, alert: Alert) -> Result<Checked, String> {
        proof_decl! { let ghost before = self.module.form(); }
        let mut draft = copy(self.module.json());
        proof! { lemma_form_is_object(before, self.module@); }
        put(&mut draft, "alert", alert.json());
        match Checked::of(draft) {
            Ok(it) => {
                proof! { lemma_rule_around(before, self.module@, it.form(), it@); }
                Ok(it)
            }
            Err(problems) => Err(unsaid(&problems)),
        }
    }
}

/// Why a module does not hold a rule, in words.
// unproved(no-promise): the wording of the first problem
#[verus_verify(external_body)]
fn unsaid(problems: &[Problem]) -> String {
    problems.first().map_or_else(
        || "it is not well formed".to_owned(),
        |one| match &one.name {
            Some(name) => format!("{}: {name}", one.says),
            None => one.says.to_owned(),
        },
    )
}

/// Why a query has no module.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    /// The language's parser does not read it: where it stops, and what it says.
    Syntax(Option<ByteSpan>, String),
    /// It has no query: a comment, or definitions alone.
    Empty,
    /// It is longer than a module can say places in.
    Long,
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Syntax(_, says) => write!(f, "the query does not parse: {says}"),
            Self::Empty => f.write_str("the text has no query"),
            Self::Long => f.write_str("the query is too long"),
        }
    }
}
impl std::error::Error for Refused {}

/// A lowering at work.
#[verus_verify]
pub struct Session<'q> {
    /// The profile it follows.
    pub profile: &'static Profile,
    text: &'q str,
    plans: Vec<(String, Json)>,
    once: Vec<String>,
    context: Vec<String>,
    bounds: Vec<Json>,
    tokenizers: Vec<(String, String)>,
    left_out: Vec<LeftOut>,
    outline: Outline,
    via: Vec<Via>,
    outside: Vec<Option<ByteSpan>>,
    parts: usize,
    large: Vec<ByteSpan>,
}

/// The plans that had names at some time, and the profile followed ([`Session::kept`]).
#[verus_verify]
pub(crate) struct Kept {
    plans: Vec<(String, Json)>,
    profile: &'static Profile,
}

verus! {

impl Kept {
    /// The plans, as the definition has them.
    pub closed spec fn named(self) -> Seq<(Seq<char>, formal::Json)> {
        members_of(self.plans@)
    }

    /// The profile.
    pub closed spec fn follows(self) -> &'static Profile {
        self.profile
    }
}

} // verus!

/// The expansions a [`Session::step_out`] set aside.
#[verus_verify]
#[must_use]
pub struct Expansions {
    via: Vec<Via>,
    outside: Vec<Option<ByteSpan>>,
}

#[verus_verify]
impl<'q> Session<'q> {
    /// What this language calls a word, by a name of its own. The first pattern
    /// of a name stays.
    #[verus_spec(
        ensures
            final(self).cuts() == if old(self).cuts().contains_key(name@) {
                old(self).cuts()
            } else {
                old(self).cuts().insert(name@, pattern@)
            },
            final(self).named() == old(self).named(),
            final(self).alone() == old(self).alone(),
            final(self).set_aside() == old(self).set_aside(),
            final(self).call() == old(self).call(),
            final(self).large() == old(self).large(),
            final(self).speaks() == old(self).speaks(),
    )]
    pub fn tokenizer(&mut self, name: &str, pattern: &str) {
        if !declares(&self.tokenizers, name) {
            self.tokenizers.push((name.to_owned(), pattern.to_owned()));
            proof! { assert(self.tokenizers@.drop_last() =~= old(self).tokenizers@); }
        }
    }

    /// What the query writes at a place.
    #[must_use]
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r@ == self.written_at(at),
    )]
    pub fn written(&self, at: ByteSpan) -> &'q str {
        self.text.get(at.start..at.end).unwrap_or_default()
    }
}

#[verus_verify]
impl Session<'_> {
    /// The profile it follows.
    #[verus_verify]
    pub(crate) const fn profile(&self) -> &'static Profile {
        self.profile
    }

    /// What is made from here to [`Self::step_in`] is in the first `depth` of
    /// these expansions only: a definition that several places read is made at
    /// the first of them, and is not that place's.
    #[verus_spec(
        ensures
            final(self).keeps(*old(self)),
            final(self).large() == old(self).large(),
    )]
    pub fn step_out(&mut self, depth: usize) -> Expansions {
        // The two are as long as each other: `enter` and `leave` change both.
        let depth = depth.min(self.via.len()).min(self.outside.len());
        Expansions {
            via: self.via.split_off(depth),
            outside: self.outside.split_off(depth),
        }
    }

    /// The end of what [`Self::step_out`] began.
    #[verus_spec(
        ensures
            final(self).keeps(*old(self)),
            final(self).large() == old(self).large(),
    )]
    pub fn step_in(&mut self, kept: Expansions) {
        let mut kept = kept;
        self.via.append(&mut kept.via);
        self.outside.append(&mut kept.outside);
    }

    /// How deep in expansions this is.
    #[must_use]
    #[verus_spec(r =>
        ensures
            true,
    )]
    pub fn expansions(&self) -> usize {
        self.via.len()
    }

    /// The query has a stage. Said from the tree too.
    #[verus_spec(
        ensures
            final(self).keeps(*old(self)),
            final(self).source() == old(self).source(),
    )]
    pub fn stage(&mut self, at: ByteSpan) {
        self.outline.stages.push((at.start, at.end));
    }
}

#[verus_verify]
impl Session<'_> {
    /// An expression or a table that a module has no room for is a box: its place.
    /// What is proved of a module is said of one that has none.
    #[verus_spec(
        ensures
            final(self).large() == old(self).large().push(at),
            final(self).source() == old(self).source(),
            final(self).named() == old(self).named(),
            final(self).alone() == old(self).alone(),
            final(self).cuts() == old(self).cuts(),
            final(self).set_aside() == old(self).set_aside(),
            final(self).call() == old(self).call(),
            final(self).follows() == old(self).follows(),
            final(self).speaks() == old(self).speaks(),
    )]
    pub fn too_large(&mut self, at: ByteSpan) {
        self.large.push(at);
        proof! { assert(self.large@.drop_last() =~= old(self).large@); }
    }

    /// How many parts were too large for a module.
    #[verus_spec(r =>
        ensures
            r == self.large().len(),
    )]
    pub(crate) const fn marks(&self) -> usize {
        self.large.len()
    }

    /// Takes the marks of what was too large, for a while.
    #[verus_spec(r =>
        ensures
            r@ == old(self).large(),
            final(self).large().len() == 0,
            final(self).source() == old(self).source(),
            final(self).named() == old(self).named(),
            final(self).alone() == old(self).alone(),
            final(self).cuts() == old(self).cuts(),
            final(self).set_aside() == old(self).set_aside(),
            final(self).call() == old(self).call(),
            final(self).follows() == old(self).follows(),
            final(self).speaks() == old(self).speaks(),
    )]
    pub(crate) fn take_large(&mut self) -> Vec<ByteSpan> {
        let mut taken = Vec::new();
        std::mem::swap(&mut taken, &mut self.large);
        taken
    }

    /// Puts them back, before those that came since.
    #[verus_spec(
        ensures
            final(self).large() == before@ + old(self).large(),
            final(self).source() == old(self).source(),
            final(self).named() == old(self).named(),
            final(self).alone() == old(self).alone(),
            final(self).cuts() == old(self).cuts(),
            final(self).set_aside() == old(self).set_aside(),
            final(self).call() == old(self).call(),
            final(self).follows() == old(self).follows(),
            final(self).speaks() == old(self).speaks(),
    )]
    pub(crate) fn again_large(&mut self, before: Vec<ByteSpan>) {
        let mut all = before;
        all.append(&mut self.large);
        self.large = all;
    }

    /// A part of the query that its module does not have, and why.
    #[verus_spec(
        ensures
            final(self).named() == old(self).named(),
            final(self).alone() == old(self).alone(),
            final(self).cuts() == old(self).cuts(),
            final(self).call() == old(self).call(),
            final(self).large() == old(self).large(),
            final(self).speaks() == old(self).speaks(),
            final(self).follows() == old(self).follows(),
            final(self).source() == old(self).source(),
    )]
    pub fn leave_out(&mut self, at: ByteSpan, because: &'static str) {
        if self.outside().is_some() {
            return;
        }
        set_one_aside(
            &mut self.left_out,
            &mut self.outline,
            LeftOut { at, because },
        );
    }

    /// Why a value of the profile it follows is open.
    #[verus_spec(r =>
        ensures
            r.name() == self.speaks() + seq![':'] + name@,
    )]
    pub(crate) fn unknown(&self, name: &str) -> Unknown {
        self.profile.unknown(name)
    }

    /// A limit that no node can state.
    #[verus_spec(
        ensures
            final(self).named() == old(self).named(),
            final(self).alone() == old(self).alone(),
            final(self).cuts() == old(self).cuts(),
            final(self).set_aside() == old(self).set_aside(),
            final(self).call() == old(self).call(),
            final(self).large() == old(self).large(),
            final(self).speaks() == old(self).speaks(),
            final(self).follows() == old(self).follows(),
    )]
    pub fn bound(&mut self, name: &str, max: Limit<u32>, reason: &str) {
        self.bounds.push(object(vec![
            ("name", text(name)),
            ("max", max.json()),
            ("reason", text(reason)),
        ]));
    }

    /// A plan with a name, which others refer to. `once` says that it is
    /// evaluated once, however many do.
    #[verus_spec(r =>
        ensures
            final(self).named() == old(self).named().push((name@, plan.formal())),
            final(self).alone() == if once {
                old(self).alone().push(name@)
            } else {
                old(self).alone()
            },
            refers(r.formal(), name@),
            final(self).follows() == old(self).follows(),
            final(self).cuts() == old(self).cuts(),
            final(self).set_aside() == old(self).set_aside(),
            final(self).call() == old(self).call(),
            final(self).large() == old(self).large(),
            final(self).speaks() == old(self).speaks(),
    )]
    pub fn plan(&mut self, name: &str, plan: Plan, once: bool) -> Plan {
        self.plans.push((name.to_owned(), plan.json()));
        proof! { assert(members_of(self.plans@) =~= old(self).named().push((name@, plan.formal()))); }
        if once {
            self.once.push(name.to_owned());
            proof! { assert(self.alone() =~= old(self).alone().push(name@)); }
        }
        Plan::named(name)
    }

    /// Whether a plan has this name.
    #[must_use]
    #[verus_spec(r => ensures r == is_named(self.named(), name@))]
    pub fn has_plan(&self, name: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.plans@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.named()[k]).0 != name@,
            decreases self.plans@.len() - i,
        ))]
        while i < self.plans.len() {
            if self.plans[i].0.as_str() == name {
                proof! { assert(self.named()[i as int].0 == name@); }
                return true;
            }
            i += 1;
        }
        false
    }

    /// The plans that have names so far, once more, with the profile.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.named() == self.named(),
            r.follows() == self.follows(),
    )]
    pub(crate) fn kept(&self) -> Kept {
        Kept {
            plans: copied_plans(&self.plans),
            profile: self.profile,
        }
    }

    /// Has the plans with names that it had then.
    #[verus_spec(
        ensures
            final(self).named() == kept.named(),
            final(self).follows() == kept.follows(),
            final(self).large() == old(self).large(),
    )]
    pub(crate) fn put_back(&mut self, kept: Kept) {
        self.plans = kept.plans;
        self.profile = kept.profile;
    }

    /// Whether no two plans have one name, and none has the query's own.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r ==> !is_named(self.named(), "main"@),
            r ==> forall|i: int, j: int|
                0 <= i < j < self.named().len() ==> (#[trigger] self.named()[i]).0 != (
                    #[trigger] self.named()[j]).0,
    )]
    pub(crate) fn apart(&self) -> bool {
        !self.has_plan("main") && told_apart(&self.plans)
    }

    /// Whether the module's reader reads this plan and each that has a name so far.
    /// It reads them as one module, with this one last, so it says no too where they
    /// are not one: where a name comes twice, say.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r ==> says_some(plan.formal()),
            r ==> forall|i: int|
                0 <= i < self.named().len() ==> says_some((#[trigger] self.named()[i]).1),
    )]
    pub fn reads(&self, plan: &Plan) -> bool {
        let mut all = copied_plans(&self.plans);
        proof_decl! { let ghost before = all@; }
        proof_decl! { let ghost read = self.named().push(("main"@, plan.formal())); }
        all.push(("main".to_owned(), copy(plan.draft())));
        proof! {
            assert(members_of(all@) =~= members_of(before).push(("main"@, plan.formal())));
        }
        if !told_apart(&all) {
            return false;
        }
        let mut more = Vec::new();
        if !self.tokenizers.is_empty() {
            more.push(("tokenizers", patterns(&self.tokenizers)));
        }
        proof! {
            reveal_strlit("plans");
            reveal_strlit("alert");
            reveal_strlit("tokenizers");
        }
        let draft = assembled(self.profile, all, more);
        match Checked::of(draft) {
            Ok(_it) => {
                proof! {
                    lemma_module(_it.form(), read, _it@);
                    lemma_each_read(_it@, read);
                    assert(read[self.named().len() as int].1 == plan.formal());
                    assert forall|i: int| 0 <= i < self.named().len() implies says_some(
                        (#[trigger] self.named()[i]).1,
                    ) by {
                        assert(read[i] == self.named()[i]);
                    }
                }
                true
            }
            Err(_) => false,
        }
    }

    /// The plans that have a name, as they are drafted.
    pub(crate) fn drafts(&self) -> impl Iterator<Item = &Json> {
        self.plans.iter().map(|(_, plan)| plan)
    }

    /// The same plan, or, when it nests too deep for more, a reference to it as
    /// one with a name. Called after each stage.
    #[verus_spec(r =>
        ensures
            final(self).alone() == old(self).alone(),
            r == plan && final(self).named() == old(self).named() || exists|name: Seq<char>|
                !is_named(old(self).named(), name) && name != "main"@ && final(self).named()
                    == old(self).named().push((name, plan.formal())) && #[trigger] refers(
                    r.formal(),
                    name,
                ),
            final(self).cuts() == old(self).cuts(),
            final(self).set_aside() == old(self).set_aside(),
            final(self).call() == old(self).call(),
            final(self).follows() == old(self).follows(),
            final(self).large() == old(self).large(),
            final(self).speaks() == old(self).speaks(),
    )]
    pub fn eased(&mut self, plan: Plan) -> Plan {
        if inputs(plan.draft()) < DEEP {
            return plan;
        }
        self.parts = self.parts.saturating_add(1);
        let name = part_name(self.parts);
        // "main" is the name of the last plan, which is not there yet.
        if self.has_plan(&name) || name.as_str() == "main" {
            return plan;
        }
        self.plan(&name, plan, false)
    }

    /// What the query's tree was said to have.
    #[cfg(test)]
    pub(crate) fn outline(&self) -> &Outline {
        &self.outline
    }
}

#[verus_verify]
impl<'q> Session<'q> {
    /// One for a query.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.named().len() == 0,
            r.alone().len() == 0,
            r.set_aside().len() == 0,
            r.cuts() == Map::<Seq<char>, Seq<char>>::empty(),
            r.call() is None,
            r.large().len() == 0,
            r.follows() == profile,
            r.source() == text@,
    )]
    pub fn new(profile: &'static Profile, text: &'q str) -> Self {
        Self {
            profile,
            text,
            plans: Vec::new(),
            once: Vec::new(),
            context: Vec::new(),
            bounds: Vec::new(),
            tokenizers: Vec::new(),
            left_out: Vec::new(),
            outline: Outline {
                shapes: Vec::new(),
                stages: Vec::new(),
                aside: Vec::new(),
            },
            via: Vec::new(),
            outside: Vec::new(),
            parts: 0,
            large: Vec::new(),
        }
    }

    /// The profile it follows.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r == self.follows(),
    )]
    pub(crate) const fn followed(&self) -> &'static Profile {
        self.profile
    }

    /// Whether it made a box of something for its size so far.
    #[verus_spec(r =>
        ensures
            r == (self.large().len() > 0),
    )]
    pub(crate) const fn made_large(&self) -> bool {
        !self.large.is_empty()
    }

    /// What is made from here to [`Self::leave`] is what a name stands for.
    /// `definition` is `query`, or the name the context gives where the
    /// definition is from.
    #[verus_spec(
        ensures
            final(self).keeps(*old(self)),
            final(self).large() == old(self).large(),
    )]
    pub fn enter(&mut self, name: &str, call: ByteSpan, definition: &str) {
        self.via.push(Via {
            name: name.to_owned(),
            at: Some(self.place(call)),
            definition: definition.to_owned(),
        });
        self.outside.push(match self.outside() {
            Some(at) => Some(at),
            None if definition == "query" => None,
            None => Some(call),
        });
    }

    /// The end of what the last [`Self::enter`] began.
    #[verus_spec(
        ensures
            final(self).keeps(*old(self)),
            final(self).large() == old(self).large(),
    )]
    pub fn leave(&mut self) {
        self.via.pop();
        self.outside.pop();
    }

    /// The query has a connective, over these parts. Said from the tree, before
    /// anything is made of it.
    #[verus_spec(
        ensures
            final(self).keeps(*old(self)),
            final(self).large() == old(self).large(),
            final(self).source() == old(self).source(),
    )]
    pub fn connective(&mut self, at: ByteSpan, what: Connective, of: &[ByteSpan]) {
        let mut parts = Vec::with_capacity(of.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                self.keeps(*old(self)),
        ))]
        for part in of {
            parts.push((part.start, part.end));
        }
        self.outline.shapes.push(Shape {
            at: (at.start, at.end),
            what,
            of: parts,
        });
    }

    /// The lowering read something of the context: `column_type::T.Account`.
    #[verus_spec(
        ensures
            final(self).keeps(*old(self)),
            final(self).large() == old(self).large(),
            final(self).call() == old(self).call(),
    )]
    pub fn used(&mut self, name: String) {
        if !is_among(&self.context, &name) {
            self.context.push(name);
        }
    }
}

/// Whether a name is one of these.
#[verus_spec(r =>
    ensures
        r == views(all@).contains(name@),
)]
pub(crate) fn is_among(all: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ != name@,
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if all[i].as_str() == name {
            proof! { assert(views(all@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Session<'_> {
    /// Where a part is, for its `at`: where the query writes it, or, inside a
    /// definition that the query's text does not hold, where the query calls it.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r == match self.call() {
                Some(call) => call,
                None => at,
            },
    )]
    pub fn place(&self, at: ByteSpan) -> ByteSpan {
        match self.outside() {
            Some(call) => call,
            None => at,
        }
    }

    /// The expansions a part is in, outermost first.
    #[must_use]
    #[verus_spec]
    pub fn via(&self) -> &[Via] {
        &self.via
    }

    /// Where the query calls the definition a part is in, if its text does not
    /// hold that.
    #[verus_spec(r =>
        ensures
            r == self.call(),
    )]
    fn outside(&self) -> Option<ByteSpan> {
        match self.outside.last() {
            Some(at) => *at,
            None => None,
        }
    }
}

#[verus_verify]
impl Session<'_> {
    #[rustfmt::skip]
    verus! {

/// The text of the query.
pub closed spec fn source(self) -> Seq<char> {
    self.text@
}

/// The profile it follows, which a proof of another module cannot read off the field.
pub closed spec fn follows(self) -> &'static Profile {
    self.profile
}

/// What it left out so far.
pub closed spec fn set_aside(self) -> Seq<LeftOut> {
    self.left_out@
}

/// Where the query calls the innermost definition it is in, where its text does
/// not hold that.
pub closed spec fn call(self) -> Option<ByteSpan> {
    if self.outside@.len() == 0 {
        None
    } else {
        self.outside@.last()
    }
}

/// Where it made a box of something for its size so far.
pub closed spec fn large(self) -> Seq<ByteSpan> {
    self.large@
}

/// The words it has names for so far, as a module's tokenizers.
pub closed spec fn cuts(self) -> Map<Seq<char>, Seq<char>> {
    cuts_of(self.tokenizers@)
}

/// The plans it has names for so far, as the definition has them.
pub closed spec fn named(self) -> Seq<(Seq<char>, formal::Json)> {
    members_of(self.plans@)
}

/// The names of those that are evaluated once, however many refer to them.
pub closed spec fn alone(self) -> Seq<Seq<char>> {
    self.once@.map_values(|one: String| one@)
}

/// The rows of the profile it follows.
pub closed spec fn rows(self) -> RowsSay {
    self.profile.says().rows
}

/// The language of the profile it follows.
pub closed spec fn speaks(self) -> Seq<char> {
    self.profile.says().language
}

/// The language is that of the profile it follows.
pub proof fn lemma_speaks(self)
    ensures
        self.speaks() == self.follows().says().language,
{
}

/// Whether it has the plans of another, and says the rest that a module has of its
/// query as that did.
pub open spec fn keeps(self, of: Self) -> bool {
    &&& self.named() == of.named()
    &&& self.alone() == of.alone()
    &&& self.cuts() == of.cuts()
    &&& self.set_aside() == of.set_aside()
    &&& self.large() == of.large()
    &&& self.follows() == of.follows()
}

/// [`Self::keeps`], but for what it left out: the plans, the plans evaluated once and
/// the words it has names for, and what was too large, to which more may be added. A part
/// that leaves out of the module what changes nothing there (`leave_out`) keeps these.
pub open spec fn keeps_but_aside(self, of: Self) -> bool {
    &&& self.named() == of.named()
    &&& self.alone() == of.alone()
    &&& self.cuts() == of.cuts()
    &&& self.large().len() >= of.large().len()
    &&& forall|i: int| 0 <= i < of.large().len() ==> self.large()[i] == #[trigger] of.large()[i]
}

} // verus!
    /// The module of a language whose queries hold regular expressions, checked
    /// against the query: a part with a pattern that a module does not read is a
    /// box.
    ///
    /// # Errors
    ///
    /// When the text is too long to say places in.
    #[verus_spec(r =>
        ensures
            r matches Err(why) ==> why is Long,
            r matches Ok(it) ==> it.as_drafted ==> module_says(
                it.module@,
                boxed_all(self.named().push(("main"@, main.formal()))),
            ),
            r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> module_says(
                it.module@,
                self.named().push(("main"@, main.formal())),
            ),
            r matches Ok(it) ==> it.as_drafted ==> each_its_name(
                self.named().push(("main"@, main.formal())),
            ),
            r matches Ok(it) ==> it.as_drafted ==> it.left_out@ == self.set_aside(),
            r matches Ok(it) ==> it.as_drafted ==> it.module@.tokenizers == self.cuts(),
            r matches Ok(it) ==> it.as_drafted ==> it.module@.once == self.alone().to_set(),
            r matches Ok(it) ==> it.as_drafted ==> it.module@.alert is None,
            r matches Ok(it) ==> it.as_drafted ==> it.large@ == self.large(),
    )]
    pub fn finish_boxing(self, main: Plan) -> Result<Lowered, Refused> {
        let mut unread = Vec::new();
        let mut of = self;
        proof_decl! { let ghost before = of.named(); }
        proof_decl! { let ghost last = ("main"@, main.formal()); }
        let plans = of.plans;
        let mut all: Vec<(String, Json)> = Vec::with_capacity(plans.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == plans@,
                before == members_of(plans@),
                all@.len() == iter.index(),
                forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k]).0@ == before[k].0
                    && json(all@[k].1) == boxed(before[k].1),
                unread@.len() == 0 ==>
                    forall|k: int| 0 <= k < all@.len() ==> json((#[trigger] all@[k]).1) == before[k].1,
        ))]
        for (name, plan) in plans {
            proof! {
                assert(before[iter.index() as int].0 == name@);
                assert(before[iter.index() as int].1 == json(plan));
            }
            let plan = boxing(plan, &mut unread);
            all.push((name, plan));
        }
        let main = Plan::from_json(boxing(main.json(), &mut unread));
        proof! {
            let after = members_of(all@).push(("main"@, main.formal()));
            assert(after =~= boxed_all(before.push(last)));
            assert(unread@.len() == 0 ==> after =~= before.push(last));
        }
        of.plans = all;
        let r = of.finish(main);
        proof! {
            if r is Ok && r->Ok_0.as_drafted {
                let after = of.named().push(("main"@, main.formal()));
                let named = before.push(last);
                assert(each_its_name(after));
                assert forall|i: int, k: int| 0 <= i < k < named.len() implies (#[trigger] named[i]).0
                    != (#[trigger] named[k]).0 by {
                    assert(after[i].0 == named[i].0 && after[k].0 == named[k].0);
                }
            }
        }
        match r {
            Ok(it) => Ok(Lowered { unread, ..it }),
            Err(why) => Err(why),
        }
    }

    /// The module, checked against the query. It is for a language whose regular
    /// expressions are all its lowering's own; the others call
    /// [`Self::finish_boxing`].
    ///
    /// # Errors
    ///
    /// When the text is too long to say places in.
    #[verus_spec(r =>
        ensures
            r matches Err(why) ==> why is Long,
            r matches Ok(it) ==> it.as_drafted ==> module_says(
                it.module@,
                self.named().push(("main"@, main.formal())),
            ),
            r matches Ok(it) ==> it.as_drafted ==> each_its_name(
                self.named().push(("main"@, main.formal())),
            ),
            r matches Ok(it) ==> it.as_drafted ==> it.left_out@ == self.set_aside(),
            r matches Ok(it) ==> it.as_drafted ==> it.module@.tokenizers == self.cuts(),
            r matches Ok(it) ==> it.as_drafted ==> it.module@.once == self.alone().to_set(),
            r matches Ok(it) ==> it.as_drafted ==> it.module@.alert is None,
            r matches Ok(it) ==> it.as_drafted ==> it.large@ == self.large(),
    )]
    pub fn finish(self, main: Plan) -> Result<Lowered, Refused> {
        let mut plans = self.plans;
        plans.push(("main".to_owned(), main.json()));
        let mut more = Vec::new();
        if !self.once.is_empty() {
            more.push(("once", names(&self.once)));
        }
        if !self.context.is_empty() {
            more.push(("context", names(&self.context)));
        }
        if !self.bounds.is_empty() {
            more.push(("bounds", list(self.bounds)));
        }
        proof_decl! { let ghost rest = written(more@); }
        if !self.tokenizers.is_empty() {
            more.push(("tokenizers", patterns(&self.tokenizers)));
        }
        proof! {
            reveal_strlit("once");
            reveal_strlit("context");
            let alone = "once"@;
            assert forall|i: int| 1 <= i < more@.len() implies (#[trigger] written(more@)[i]).0 != alone by {}
            if self.once@.len() == 0 {
                lemma_absent(written(more@));
            } else {
                lemma_there(written(more@), 0);
            }
            reveal_strlit("context");
            reveal_strlit("bounds");
            reveal_strlit("tokenizers");
            let key = "tokenizers"@;
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).0 != key by {}
            if self.tokenizers@.len() == 0 {
                assert(written(more@) =~= rest);
                lemma_absent(rest);
            } else {
                lemma_there(written(more@), more@.len() - 1);
            }
        }
        let draft = assembled(self.profile, plans, more);
        let guide = Guide::of(&draft, &self.outline);
        let kept = copy(&draft);
        match seal(draft, &self.outline, &guide, self.text.len()) {
            Ok(module) => {
                proof! {
                    assert(members_of(plans@) =~= self.named().push(("main"@, main.formal())));
                    lemma_module(module.form(), members_of(plans@), module@);
                    lemma_module_names(module.form(), members_of(plans@), module@);
                    lemma_module_cuts(module.form(), self.tokenizers@, module@);
                    lemma_module_once(module.form(), self.once@, module@);
                    lemma_module_alert(module.form(), module@);
                }
                Ok(Lowered {
                    module,
                    left_out: self.left_out,
                    gave_up: None,
                    mended: Vec::new(),
                    as_drafted: true,
                    unread: Vec::new(),
                    large: self.large,
                    guessed: Vec::new(),
                })
            }
            Err(broken) => match redrawn(&broken, &kept, self.profile, self.text, &self.outline) {
                Some((module, mended)) => Ok(Lowered {
                    module,
                    left_out: self.left_out,
                    gave_up: None,
                    mended,
                    as_drafted: false,
                    unread: Vec::new(),
                    large: self.large,
                    guessed: Vec::new(),
                }),
                None => whole(self.profile, self.text, said(&broken, self.text)),
            },
        }
    }
}

/// Another draft of a query whose own breaks a rule of a module, with what was
/// made a box in it. It is sealed as the first one was. That it keeps what the
/// lowering meant is tested, not proved.
///
/// A part that got lost is a bug here, and a box would hide it. A stage that a
/// module can't say is the query's. One that nests too deep for a module counts
/// as outside the text too.
#[verus_verify(external_body)]
fn redrawn(
    broken: &Broken,
    kept: &Json,
    profile: &'static Profile,
    query: &str,
    outline: &Outline,
) -> Option<(Checked, Vec<String>)> {
    if !matches!(broken, Broken::Form(_) | Broken::Span) {
        return None;
    }
    let (draft, mended) = mended(kept, &profile.language, query)?;
    let guide = Guide::of(&draft, outline);
    let module = seal(draft, outline, &guide, query.len()).ok()?;
    Some((module, mended))
}

/// The draft of a module. What else it says goes in under its own names.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < more@.len() ==> (#[trigger] more@[i]).0@ != "plans"@
            && more@[i].0@ != "alert"@,
    ensures
        get(json(r), "plans"@) == Some(formal::Json::Object(members_of(plans@))),
        get(json(r), "tokenizers"@) == member(written(more@), "tokenizers"@),
        get(json(r), "once"@) == member(written(more@), "once"@),
        get(json(r), "alert"@) == Some(formal::Json::Null),
)]
fn assembled(
    profile: &Profile,
    plans: Vec<(String, Json)>,
    more: Vec<(&'static str, Json)>,
) -> Json {
    let named = Json {
        at: 0,
        kind: Is::Object(plans),
    };
    proof! { lemma_json(named); }
    let mut of = vec![
        ("mir", text("1.0")),
        ("language", text(profile.language())),
        ("profile", text(profile.name())),
        ("plans", named),
        ("alert", no_rule()),
    ];
    proof_decl! { let ghost first = written(of@); }
    proof! { assert(first[3] == ("plans"@, json(named))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == more@,
            written(of@) == first + written(more@).take(iter.index() as int),
    ))]
    for one in more {
        proof_decl! { let ghost before = written(of@); }
        proof! {
            let i = iter.index() as int;
            assert(written(more@).take(i + 1) =~= written(more@).take(i).push(written(more@)[i]));
        }
        of.push(one);
        proof! { assert(written(of@) =~= before.push((one.0@, json(one.1)))); }
    }
    proof! {
        reveal_strlit("plans");
        reveal_strlit("alert");
        assert(written(more@).take(more@.len() as int) =~= written(more@));
        let all = written(of@);
        assert(all[3] == first[3]);
        assert(all[4] == first[4]);
        assert forall|n: int| 3 < n < all.len() implies (#[trigger] all[n]).0 != "plans"@ by {
            if n >= 5 {
                assert(all[n] == written(more@)[n - 5]);
            }
        }
        lemma_there(all, 3);
        assert forall|n: int| 4 < n < all.len() implies (#[trigger] all[n]).0 != "alert"@ by {
            assert(all[n] == written(more@)[n - 5]);
        }
        lemma_there(all, 4);
        reveal_strlit("mir");
        reveal_strlit("language");
        reveal_strlit("profile");
        reveal_strlit("tokenizers");
        assert forall|i: int| 0 <= i < first.len() implies (#[trigger] first[i]).0
            != "tokenizers"@ by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
        lemma_after(first, written(more@), "tokenizers"@);
        reveal_strlit("once");
        assert forall|i: int| 0 <= i < first.len() implies (#[trigger] first[i]).0
            != "once"@ by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        }
        lemma_after(first, written(more@), "once"@);
    }
    object(of)
}

verus! {

/// Whether one of some plans has a name.
pub open spec fn is_named(plans: Seq<(Seq<char>, formal::Json)>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < plans.len() && (#[trigger] plans[i]).0 == name
}

/// Whether a written plan is a reference to the one of this name.
pub open spec fn refers(j: formal::Json, name: Seq<char>) -> bool {
    is_node(j, "ref"@, seq![("plan"@, formal::Json::Str(name))])
}

} // verus!

/// `null`, which a query of its own has in place of an alert level.
#[verus_spec(r =>
    ensures
        json(r) == formal::Json::Null,
)]
const fn no_rule() -> Json {
    Json {
        at: 0,
        kind: Is::Null,
    }
}

/// Plans with their names, once more.
#[verus_spec(r =>
    ensures
        members_of(r@) == members_of(of@),
)]
fn copied_plans(of: &[(String, Json)]) -> Vec<(String, Json)> {
    let mut all: Vec<(String, Json)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            members_of(all@) == members_of(of@).take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let one = (of[i].0.as_str().to_owned(), copy(&of[i].1));
        proof_decl! { let ghost before = all@; }
        proof! { assert((one.0@, json(one.1)) == members_of(of@)[i as int]); }
        all.push(one);
        proof! {
            assert(members_of(all@) =~= members_of(before).push(members_of(of@)[i as int]));
            assert(members_of(of@).take(i + 1) =~= members_of(of@).take(i as int).push(
                members_of(of@)[i as int],
            ));
        }
        i += 1;
    }
    proof! { assert(members_of(of@).take(i as int) =~= members_of(of@)); }
    all
}

/// Whether no name comes twice.
#[verus_spec(r =>
    ensures
        r ==> forall|i: int, j: int|
            0 <= i < j < of@.len() ==> (#[trigger] members_of(of@)[i]).0 != (
            #[trigger] members_of(of@)[j]).0,
)]
fn told_apart(of: &[(String, Json)]) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= of@.len(),
            forall|a: int, b: int| 0 <= a < b < j ==> (#[trigger] of@[a]).0@ != (#[trigger] of@[b]).0@,
        decreases of@.len() - j,
    ))]
    while j < of.len() {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < of@.len(),
                forall|a: int| 0 <= a < i ==> (#[trigger] of@[a]).0@ != of@[j as int].0@,
            decreases j - i,
        ))]
        while i < j {
            if of[i].0.as_str() == of[j].0.as_str() {
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    true
}

#[verus_spec(r => ensures json(r) == each(of@))]
fn names(of: &[String]) -> Json {
    let mut all = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < all@.len() ==> json(#[trigger] all@[k]) == formal::Json::Str(of@[k]@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(text(of[i].as_str()));
        i += 1;
    }
    proof! { assert(listed(all@)->List_0 =~= each(of@)->List_0); }
    list(all)
}

/// Lists a part that the module does not have, where it is not listed yet, and tells
/// the outline.
// unproved(no-promise): what the session says it left out is for a person and for
// `seal`, which holds the module to it
#[verus_verify(external_body)]
fn set_one_aside(all: &mut Vec<LeftOut>, outline: &mut Outline, one: LeftOut) {
    if !all.contains(&one) {
        outline.aside.push((one.at.start, one.at.end));
        all.push(one);
    }
}

/// The name of a part that a plan was too deep for.
#[verus_verify(external_body)]
fn part_name(of: usize) -> String {
    format!("part::{of}")
}

/// Names, each with its pattern.
#[verus_spec(r =>
    ensures
        json(r) == formal::Json::Object(cut_members(of@)),
)]
fn patterns(of: &[(String, String)]) -> Json {
    let mut all: Vec<(&str, Json)> = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k]).0@ == of@[k].0@
                && json(all@[k].1) == formal::Json::Str(of@[k].1@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push((of[i].0.as_str(), text(of[i].1.as_str())));
        i += 1;
    }
    proof! { assert(written(all@) =~= cut_members(of@)); }
    object(all)
}

/// Whether one of some words has this name.
#[verus_spec(r =>
    ensures
        r == cuts_of(of@).contains_key(name@),
)]
fn declares(of: &[(String, String)], name: &str) -> bool {
    proof! { lemma_cuts_names(of@, name@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k]).0@ != name@,
            cuts_of(of@).contains_key(name@) <==> exists|k: int|
                0 <= k < of@.len() && (#[trigger] of@[k]).0@ == name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].0.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// How many plans nest in each other, by the inputs of nodes.
// unproved(no-promise): how deep a plan may nest before it is given a name is ours
#[verus_verify(external_body)]
fn inputs(plan: &Json) -> usize {
    let mut deep = 0;
    let mut level = vec![plan];
    while !level.is_empty() && deep < DEEP {
        deep += 1;
        level = level
            .into_iter()
            .filter_map(|plan| match &plan.kind {
                Is::Object(members) => Some(members),
                _ => None,
            })
            .flatten()
            .filter(|(name, _)| {
                matches!(
                    name.as_str(),
                    "input" | "left" | "right" | "inputs" | "plan"
                )
            })
            .flat_map(|(_, below)| match &below.kind {
                Is::List(all) => all.iter().collect::<Vec<_>>(),
                _ => vec![below],
            })
            .collect();
    }
    deep
}

/// The whole query as one box: what is said of one that cannot be lowered.
///
/// # Errors
///
/// When the text is too long to say places in.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok(it) ==> it.gave_up is Some && !it.as_drafted,
)]
pub fn whole(profile: &'static Profile, query: &str, because: String) -> Result<Lowered, Refused> {
    match one_box(profile, query) {
        Some(module) => Ok(Lowered {
            module,
            left_out: Vec::new(),
            gave_up: Some(because),
            mended: Vec::new(),
            as_drafted: false,
            unread: Vec::new(),
            large: Vec::new(),
            guessed: Vec::new(),
        }),
        None => Err(Refused::Long),
    }
}

/// The module that has one box alone.
#[verus_verify(external_body)]
fn one_box(profile: &'static Profile, query: &str) -> Option<Checked> {
    let at = ByteSpan::new(0, query.len());
    let of = Boxed::new(
        &profile.language,
        Why::Unsupported,
        vec![Argument::Of(crate::form::Term::text(query))],
    );
    let main = Plan::boxed(of, Vec::new(), BoxRows::Any).at(at, &[]);
    let draft = object(vec![
        ("mir", text("1.0")),
        ("language", text(&profile.language)),
        ("profile", text(&profile.name)),
        ("plans", object(vec![("main", main.json())])),
        ("alert", no_rule()),
    ]);
    seal(draft, &Outline::default(), &Guide::default(), query.len()).ok()
}

/// What a refused draft lacks, in words.
#[verus_verify(external_body)]
fn said(broken: &Broken, query: &str) -> String {
    let there = |at: &(usize, usize)| query.get(at.0..at.1).unwrap_or_default().to_owned();
    match broken {
        Broken::Form(problems) => problems
            .iter()
            .map(|Problem { says, name, .. }| {
                name.as_ref()
                    .map_or_else(|| (*says).to_owned(), |name| format!("{says}: {name}"))
            })
            .collect::<Vec<_>>()
            .join("; "),
        Broken::Span => "a part of the draft says it is outside the text".to_owned(),
        Broken::Shape(at) => format!("the draft does not keep `{}`", there(at)),
        Broken::Stage(at) => format!("the draft has no `{}`", there(at)),
    }
}

verus! {

impl Session<'_> {
    /// What the query writes at a place, as [`Session::written`] reads it; nothing is said of it.
    pub uninterp spec fn written_at(self, at: ByteSpan) -> Seq<char>;
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// A module that does not hold a rule is refused with its first problem, and the name it
    /// is about.
    #[test]
    fn a_module_that_does_not_hold_a_rule_says_its_first_problem() {
        let problem = |says, name: Option<&str>| Problem {
            at: 3,
            says,
            name: name.map(str::to_owned),
        };
        assert_eq!(unsaid(&[]), "it is not well formed");
        assert_eq!(
            unsaid(&[problem("a test is missing", None)]),
            "a test is missing"
        );
        assert_eq!(
            unsaid(&[
                problem("a plan is not named", Some("main")),
                problem("a test is missing", None),
            ]),
            "a plan is not named: main"
        );
    }

    /// Plans are read as one module: a reference to one that has no name is not, and nor
    /// are two plans of one name.
    #[test]
    fn plans_are_read_with_those_that_have_names() {
        let profile = crate::datadog::profile().unwrap();
        let mut s = Session::new(profile, "");
        let language = profile.language().to_owned();
        let one = || {
            let of = Boxed::new(
                &language,
                Why::Unsupported,
                vec![Argument::Of(crate::form::Term::text("x"))],
            );
            Plan::boxed(of, Vec::new(), BoxRows::Any).at(ByteSpan::new(0, 0), &[])
        };
        assert!(s.reads(&one()));
        assert!(!s.reads(&Plan::named("a")));
        let a = s.plan("a", one(), false);
        assert!(s.reads(&a));
        s.plan("a", one(), false);
        assert!(!s.reads(&one()));
    }

    /// A name is declared once, with the pattern that it was first given.
    #[test]
    fn the_first_pattern_of_a_name_stays() {
        let mut s = Session::new(crate::datadog::profile().unwrap(), "");
        s.tokenizer("one", "a+");
        s.tokenizer("two", "b+");
        s.tokenizer("one", "c+");
        let words = [("one", "a+"), ("two", "b+")].map(|(n, p)| (n.to_owned(), p.to_owned()));
        assert_eq!(s.tokenizers, words);
    }

    /// A part is listed once, and the outline is told of it once.
    #[test]
    fn a_part_is_set_aside_once() {
        let (mut all, mut outline) = (Vec::new(), Outline::default());
        let part = |start: usize| LeftOut {
            at: ByteSpan::new(start, start + 1),
            because: "no alert",
        };
        for start in [0, 2, 0] {
            set_one_aside(&mut all, &mut outline, part(start));
        }
        assert_eq!(all, [part(0), part(2)]);
        assert_eq!(outline.aside, [(0, 1), (2, 3)]);
    }

    /// The names of parts tell them apart.
    #[test]
    fn a_part_is_named_by_its_number() {
        assert_eq!(part_name(1), "part::1");
        assert_eq!(part_name(12), "part::12");
    }

    /// The longest way down through inputs is counted, and no further than a
    /// plan may nest.
    #[test]
    fn inputs_are_counted_as_far_as_a_plan_may_nest() {
        let leaf = || object(vec![("node", text("events"))]);
        let over = |below: Json| object(vec![("node", text("filter")), ("input", below)]);
        assert_eq!(inputs(&leaf()), 1);
        let two = list(vec![leaf(), over(leaf())]);
        assert_eq!(inputs(&object(vec![("inputs", two)])), 3);
        let deep = (0..DEEP).fold(leaf(), |plan, _| over(plan));
        assert_eq!(inputs(&deep), DEEP);
    }
}
