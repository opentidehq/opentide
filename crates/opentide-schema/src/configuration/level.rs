//! The level of a lint's finding: the catalogue's, then what `lint.toml` says
//! ([`resolve_level`]), and whether a run fails ([`fails`]).
//!
//! Proved against `specs/linting.md`, "Which level applies", which RFC 0048,
//! Appendix A, writes out. Codes, groups and checks are numbers here:
//! [`super::lints`] gives each its number, and [`super::lint`] reads the file.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conditions::applying;
use super::conditions::{Conditions, Named, Object, Text, applies, same};

/// What a finding of a lint does to a run, from the most severe down.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Level {
    /// The rule cannot work.
    Error,
    /// Something is wrong, and there is a fix.
    Warning,
    /// Worth doing. The team decides.
    Advisory,
    /// A question for the author or their coding agent.
    Info,
    /// Not reported and not counted.
    Off,
}

/// A name on the left of a level. No code has a group's name, so the two never
/// meet.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    /// A lint's code.
    Code(u32),
    /// A group of lints.
    Group(u32),
}

/// A level set for a name.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Set {
    /// The code or the group.
    pub name: Name,
    /// Its level.
    pub level: Level,
}

/// One `[[overrides]]` entry of `lint.toml`.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Override {
    /// Its name, unique in a file.
    pub name: Text,
    /// When it applies.
    pub conditions: Conditions,
    /// The levels it sets.
    pub codes: Vec<Set>,
    /// Whether a comment may allow a finding of these codes, when it says so.
    pub allow: Option<bool>,
}

/// What the catalogue says of a lint.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lint {
    /// Its code.
    pub code: u32,
    /// Its group.
    pub group: u32,
    /// The check that reports it.
    pub check: u32,
    /// Its default level.
    pub level: Level,
}

/// The `severity` of a check.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckLevel {
    /// The check.
    pub check: u32,
    /// The level of its findings.
    pub level: Level,
}

/// `lint.toml`, merged. `codes` holds `[codes]` and every `[<check>.codes]`.
#[verus_verify]
#[derive(Clone, Debug, Default)]
pub struct Policy<'a> {
    /// The `severity` of each check that sets one.
    pub severity: Vec<CheckLevel>,
    /// The levels set for the whole workspace.
    pub codes: Vec<Set>,
    /// `[[overrides]]`, in file order.
    pub overrides: Vec<&'a Override>,
}

/// The setting a level came from.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum From {
    /// The catalogue.
    Default,
    /// The `severity` of the lint's check.
    Check,
    /// `[codes]`, under this name.
    Codes(Name),
    /// The entry of `[[overrides]]` at this place, under this name.
    Override(usize, Name),
}

/// The level of a finding, the setting it came from, and whether a comment may
/// allow the finding.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Decision {
    /// The level.
    pub level: Level,
    /// Where it came from.
    pub from: From,
    /// Whether an allow comment removes the finding.
    pub allow: bool,
}

/// Whether two names are the same.
#[verus_spec(r =>
    ensures
        r == (a == b),
)]
fn same_as(a: Name, b: Name) -> bool {
    match (a, b) {
        (Name::Code(a), Name::Code(b)) | (Name::Group(a), Name::Group(b)) => a == b,
        _ => false,
    }
}

/// The level a table sets for a name: the last one, when it names it twice.
#[verus_spec(r =>
    ensures
        r == set_to(s@, n),
)]
fn level_set(s: &[Set], n: Name) -> Option<Level> {
    let mut i: usize = s.len();
    proof! { assert(s@.take(i as int) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            set_to(s@, n) == set_to(s@.take(i as int), n),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof! { assert(s@.take(i + 1).drop_last() =~= s@.take(i as int)); }
        if same_as(s[i].name, n) {
            return Some(s[i].level);
        }
    }
    None
}

/// The `severity` set for a check.
#[verus_spec(r =>
    ensures
        r == severity_of(s@, c),
)]
fn severity_set(s: &[CheckLevel], c: u32) -> Option<Level> {
    let mut i: usize = s.len();
    proof! { assert(s@.take(i as int) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            severity_of(s@, c) == severity_of(s@.take(i as int), c),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof! { assert(s@.take(i + 1).drop_last() =~= s@.take(i as int)); }
        if s[i].check == c {
            return Some(s[i].level);
        }
    }
    None
}

/// The name by which a table sets the lint, with the level: a code beats its
/// group.
#[verus_spec(r =>
    ensures
        r is Some == named(s@, *l) is Some,
        r matches Some((n, level)) ==> named(s@, *l) == Some(n) && set_to(s@, n) == Some(level),
)]
fn set_for(s: &[Set], l: &Lint) -> Option<(Name, Level)> {
    if let Some(level) = level_set(s, Name::Code(l.code)) {
        return Some((Name::Code(l.code), level));
    }
    let level = level_set(s, Name::Group(l.group))?;
    Some((Name::Group(l.group), level))
}

/// The level of a finding of `l`, the setting it came from, and whether a
/// comment may allow it.
///
/// `case` is the level of the finding's case in the catalogue, if it has one.
/// `block` is the finding's own block, or `None` for a finding on the whole
/// object.
#[must_use]
#[verus_spec(r =>
    requires
        block is Some ==> block->0 < o.blocks@.len(),
    ensures
        r == level_of(*p, *l, case, *o, block),
)]
#[expect(
    clippy::many_single_char_names,
    reason = "the names of the contract in RFC 0048, Appendix A"
)]
#[expect(
    clippy::collapsible_if,
    reason = "Verus reads no `let` in a condition of two parts"
)]
pub fn resolve_level(
    p: &Policy<'_>,
    l: &Lint,
    case: Option<Level>,
    o: &Object,
    block: Option<usize>,
) -> Decision {
    let mut d = Decision {
        level: case.unwrap_or(l.level),
        from: From::Default,
        allow: true,
    };
    if let Some(level) = severity_set(&p.severity, l.check) {
        d.level = level;
        d.from = From::Check;
    }
    if let Some(level) = level_set(&p.codes, Name::Group(l.group)) {
        d.level = level;
        d.from = From::Codes(Name::Group(l.group));
    }
    if let Some(level) = level_set(&p.codes, Name::Code(l.code)) {
        d.level = level;
        d.from = From::Codes(Name::Code(l.code));
    }
    proof_decl! { let ghost start = d; }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= p.overrides@.len(),
            block is Some ==> block->0 < o.blocks@.len(),
            d == step4(start, p.overrides@.take(i as int), *l, *o, block),
        decreases p.overrides@.len() - i,
    ))]
    while i < p.overrides.len() {
        let e = p.overrides[i];
        proof! {
            assert(p.overrides@.take(i + 1).drop_last() =~= p.overrides@.take(i as int));
            assert(p.overrides@.take(i + 1).last() == e);
        }
        if let Some((name, level)) = set_for(&e.codes, l) {
            if applies(&e.conditions, o, block) {
                d = Decision {
                    level,
                    from: From::Override(i, name),
                    allow: e.allow.unwrap_or(d.allow),
                };
            }
        }
        i += 1;
    }
    proof! { assert(p.overrides@.take(i as int) =~= p.overrides@); }
    d
}

/// Whether a run with findings of these levels fails: it is `--strict`, and one
/// is an `error` or a `warning`.
#[must_use]
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < ls@.len() && failing(#[trigger] ls@[i], strict),
)]
pub fn fails(ls: &[Level], strict: bool) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ls@.len(),
            forall|k: int| 0 <= k < i ==> !failing(#[trigger] ls@[k], strict),
        decreases ls@.len() - i,
    ))]
    while i < ls.len() {
        if strict && matches!(ls[i], Level::Error | Level::Warning) {
            proof! { assert(failing(ls@[i as int], strict)); }
            return true;
        }
        i += 1;
    }
    false
}

/// A level's place from the most severe down.
#[verus_spec(r =>
    ensures
        r == rank(l),
)]
const fn place(l: Level) -> u8 {
    match l {
        Level::Error => 0,
        Level::Warning => 1,
        Level::Advisory => 2,
        Level::Info => 3,
        Level::Off => 4,
    }
}

/// The more severe of two levels.
#[must_use]
#[verus_spec(r =>
    ensures
        r == (if rank(b) < rank(a) { b } else { a }),
)]
pub const fn most_severe(a: Level, b: Level) -> Level {
    if place(b) < place(a) { b } else { a }
}

/// The place whose level a finding on the workspace takes: the first of the
/// most severe ones that are not `off`, or none when fewer than `needs` are
/// left.
#[must_use]
#[verus_spec(r =>
    ensures
        r is None <==> (left(ls@) < needs || left(ls@) == 0),
        r matches Some(at) ==> {
            &&& at < ls@.len()
            &&& ls@[at as int] != Level::Off
            &&& forall|k: int|
                0 <= k < ls@.len() && #[trigger] ls@[k] != Level::Off ==> rank(ls@[at as int])
                    <= rank(ls@[k])
            &&& forall|k: int|
                0 <= k < at && #[trigger] ls@[k] != Level::Off ==> rank(ls@[at as int]) < rank(
                    ls@[k],
                )
        },
)]
pub fn highest(ls: &[Level], needs: usize) -> Option<usize> {
    let mut on: usize = 0;
    let mut most: Option<usize> = None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ls@.len(),
            on <= i,
            on == left(ls@.take(i as int)),
            most is None <==> on == 0,
            most is None ==> forall|k: int| 0 <= k < i ==> #[trigger] ls@[k] == Level::Off,
            most matches Some(at) ==> {
                &&& at < i
                &&& ls@[at as int] != Level::Off
                &&& forall|k: int|
                    0 <= k < i && #[trigger] ls@[k] != Level::Off ==> rank(ls@[at as int])
                        <= rank(ls@[k])
                &&& forall|k: int|
                    0 <= k < at && #[trigger] ls@[k] != Level::Off ==> rank(ls@[at as int]) < rank(
                        ls@[k],
                    )
            },
        decreases ls@.len() - i,
    ))]
    while i < ls.len() {
        proof! {
            assert(ls@.take(i + 1).drop_last() =~= ls@.take(i as int));
            assert(ls@.take(i + 1).last() == ls@[i as int]);
        }
        if !matches!(ls[i], Level::Off) {
            on += 1;
            most = match most {
                Some(at) if place(ls[at]) <= place(ls[i]) => Some(at),
                _ => Some(i),
            };
        }
        i += 1;
    }
    proof! { assert(ls@.take(i as int) =~= ls@); }
    if on < needs { None } else { most }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl Named for Override {
    open spec fn called(&self) -> Seq<char> {
        self.name@
    }

    fn same_name(&self, other: &Self) -> bool {
        same(self.name.as_slice(), other.name.as_slice())
    }
}

/// A level's place from the most severe down.
pub open spec fn rank(l: Level) -> u8 {
    match l {
        Level::Error => 0,
        Level::Warning => 1,
        Level::Advisory => 2,
        Level::Info => 3,
        Level::Off => 4,
    }
}

/// How many levels are not `off`.
pub open spec fn left(ls: Seq<Level>) -> nat
    decreases ls.len(),
{
    if ls.len() == 0 {
        0
    } else {
        left(ls.drop_last()) + if ls.last() == Level::Off {
            0nat
        } else {
            1nat
        }
    }
}

/// The level a table sets for a name.
pub open spec fn set_to(s: Seq<Set>, n: Name) -> Option<Level>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s.last().name == n {
        Some(s.last().level)
    } else {
        set_to(s.drop_last(), n)
    }
}

/// The `severity` set for a check.
pub open spec fn severity_of(s: Seq<CheckLevel>, c: u32) -> Option<Level>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s.last().check == c {
        Some(s.last().level)
    } else {
        severity_of(s.drop_last(), c)
    }
}

/// Step 1, the catalogue. `case` is the level of the finding's case, if it has
/// one.
pub open spec fn step1(l: Lint, case: Option<Level>) -> Decision {
    let level = if case is Some {
        case->0
    } else {
        l.level
    };
    Decision { level, from: From::Default, allow: true }
}

/// Step 2, the check's severity.
pub open spec fn step2(d: Decision, p: Policy, l: Lint) -> Decision {
    match severity_of(p.severity@, l.check) {
        Some(level) => Decision { level, from: From::Check, ..d },
        None => d,
    }
}

/// Step 3, `[codes]`: the group, then the code.
pub open spec fn step3(d: Decision, p: Policy, l: Lint, n: Name) -> Decision {
    match set_to(p.codes@, n) {
        Some(level) => Decision { level, from: From::Codes(n), ..d },
        None => d,
    }
}

/// The name by which a table sets the lint: a code beats its group.
pub open spec fn named(s: Seq<Set>, l: Lint) -> Option<Name> {
    if set_to(s, Name::Code(l.code)) is Some {
        Some(Name::Code(l.code))
    } else if set_to(s, Name::Group(l.group)) is Some {
        Some(Name::Group(l.group))
    } else {
        None
    }
}

/// Step 4, the entries of `[[overrides]]`, in file order.
pub open spec fn step4(
    d: Decision,
    es: Seq<&Override>,
    l: Lint,
    o: Object,
    block: Option<usize>,
) -> Decision
    decreases es.len(),
{
    if es.len() == 0 {
        d
    } else {
        let before = step4(d, es.drop_last(), l, o, block);
        let e = es.last();
        match named(e.codes@, l) {
            Some(n) => if applying(e.conditions, o, block) {
                Decision {
                    level: set_to(e.codes@, n)->0,
                    from: From::Override((es.len() - 1) as usize, n),
                    allow: if e.allow is Some {
                        e.allow->0
                    } else {
                        before.allow
                    },
                }
            } else {
                before
            },
            None => before,
        }
    }
}

/// The level, the setting it came from and `allow`, as the spec gives them.
pub open spec fn level_of(
    p: Policy,
    l: Lint,
    case: Option<Level>,
    o: Object,
    block: Option<usize>,
) -> Decision {
    let start = step2(step1(l, case), p, l);
    let codes = step3(step3(start, p, l, Name::Group(l.group)), p, l, Name::Code(l.code));
    step4(codes, p.overrides@, l, o, block)
}

/// Whether a finding of a level fails a run.
pub open spec fn failing(l: Level, strict: bool) -> bool {
    strict && (l == Level::Error || l == Level::Warning)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::super::conditions::{Block, text};
    use super::*;

    const LINT: Lint = Lint {
        code: 1,
        group: 1,
        check: 1,
        level: Level::Warning,
    };
    const CODE: Name = Name::Code(1);
    const GROUP: Name = Name::Group(1);
    const OTHER: [Name; 2] = [Name::Code(2), Name::Group(2)];

    fn set(name: Name, level: Level) -> Set {
        Set { name, level }
    }

    fn on(status: &str, codes: &[Set], allow: Option<bool>) -> Override {
        Override {
            name: text(status),
            conditions: Conditions {
                status: Some(vec![text(status)]),
                ..Conditions::default()
            },
            codes: codes.to_vec(),
            allow,
        }
    }

    fn rule(statuses: &[&str]) -> Object {
        Object {
            blocks: statuses
                .iter()
                .map(|status| Block {
                    status: vec![text(status)],
                    ..Block::default()
                })
                .collect(),
            ..Object::default()
        }
    }

    fn decide(policy: &Policy<'_>, case: Option<Level>) -> (Level, From, bool) {
        let decision = resolve_level(policy, &LINT, case, &rule(&["PRODUCTION"]), Some(0));
        (decision.level, decision.from, decision.allow)
    }

    #[test]
    fn each_step_replaces_the_one_before_it() {
        let mut policy = Policy::default();
        assert_eq!(decide(&policy, None), (Level::Warning, From::Default, true));
        assert_eq!(
            decide(&policy, Some(Level::Info)),
            (Level::Info, From::Default, true)
        );
        // Settings for other lints change nothing.
        policy.severity.push(CheckLevel {
            check: 2,
            level: Level::Off,
        });
        policy.codes.extend(OTHER.map(|name| set(name, Level::Off)));
        assert_eq!(decide(&policy, None), (Level::Warning, From::Default, true));
        policy.severity.push(CheckLevel {
            check: 1,
            level: Level::Error,
        });
        assert_eq!(
            decide(&policy, Some(Level::Info)),
            (Level::Error, From::Check, true)
        );
        policy.codes.push(set(GROUP, Level::Advisory));
        assert_eq!(
            decide(&policy, None),
            (Level::Advisory, From::Codes(GROUP), true)
        );
        // A code beats its group, wherever each is written.
        policy.codes.insert(0, set(CODE, Level::Off));
        assert_eq!(decide(&policy, None), (Level::Off, From::Codes(CODE), true));
        let applies = on("PRODUCTION", &[set(GROUP, Level::Info)], None);
        policy.overrides.push(&applies);
        assert_eq!(
            decide(&policy, None),
            (Level::Info, From::Override(0, GROUP), true)
        );
    }

    #[test]
    fn the_last_entry_that_applies_and_names_the_lint_decides() {
        let first = on(
            "PRODUCTION",
            &[set(GROUP, Level::Info), set(CODE, Level::Error)],
            Some(false),
        );
        let elsewhere = on("DEVELOPMENT", &[set(CODE, Level::Off)], Some(true));
        let unnamed = on(
            "PRODUCTION",
            &OTHER.map(|name| set(name, Level::Off)),
            Some(true),
        );
        let mut policy = Policy {
            overrides: vec![&first, &elsewhere, &unnamed],
            ..Policy::default()
        };
        assert_eq!(
            decide(&policy, None),
            (Level::Error, From::Override(0, CODE), false)
        );
        // A later entry decides the level, and `allow` only when it sets it.
        let later = on("PRODUCTION", &[set(GROUP, Level::Advisory)], None);
        policy.overrides.push(&later);
        assert_eq!(
            decide(&policy, None),
            (Level::Advisory, From::Override(3, GROUP), false)
        );
        let last = on("PRODUCTION", &[set(CODE, Level::Info)], Some(true));
        policy.overrides.push(&last);
        assert_eq!(
            decide(&policy, None),
            (Level::Info, From::Override(4, CODE), true)
        );
    }

    #[test]
    fn a_finding_is_judged_by_its_own_block_and_an_object_by_any() {
        let off = on("DEVELOPMENT", &[set(CODE, Level::Off)], None);
        let policy = Policy {
            overrides: vec![&off],
            ..Policy::default()
        };
        let rule = rule(&["PRODUCTION", "DEVELOPMENT"]);
        let level = |block| resolve_level(&policy, &LINT, None, &rule, block).level;
        assert_eq!(level(Some(0)), Level::Warning);
        assert_eq!(level(Some(1)), Level::Off);
        assert_eq!(level(None), Level::Off);
    }

    #[test]
    fn a_table_that_names_a_lint_twice_holds_the_last() {
        let codes = [set(CODE, Level::Error), set(CODE, Level::Info)];
        assert_eq!(level_set(&codes, CODE), Some(Level::Info));
        let checks = [Level::Error, Level::Info].map(|level| CheckLevel { check: 1, level });
        assert_eq!(severity_set(&checks, 1), Some(Level::Info));
    }

    #[test]
    fn only_an_error_or_a_warning_fails_a_strict_run() {
        for (level, fails_strict) in [
            (Level::Error, true),
            (Level::Warning, true),
            (Level::Advisory, false),
            (Level::Info, false),
            (Level::Off, false),
        ] {
            assert_eq!(fails(&[level], true), fails_strict, "{level:?}");
            assert_eq!(
                fails(&[Level::Info, level], true),
                fails_strict,
                "{level:?}"
            );
            assert!(!fails(&[level], false), "{level:?}");
        }
        assert!(!fails(&[], true));
    }

    #[test]
    fn entries_of_two_layers_merge_by_name() {
        let (a, b) = (on("a", &[], None), on("b", &[], None));
        let again = on("a", &[], Some(false));
        assert_eq!(
            super::super::conditions::merge_overrides(&[&a, &b], &[&again]),
            [&again, &b]
        );
    }
}
