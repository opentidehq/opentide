//! The steps of a history, as text and at random.
//!
//! A history is one step a line, so a failure's report can be pasted back
//! into a test. `1` to `3` are pull requests, `a` and `b` rules:
//!
//! ```text
//! push 1: new a
//! next job: request 2 unanswered
//! merge 1
//! run again
//! ```

use super::pipeline::Layout;
use super::platforms::Platform;
use super::rules::{Change, Letter};
use super::wire::Trouble;

/// One step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// Pushes a change of one rule to a pull request, which opens it when it
    /// is not open; its staging job runs.
    Push(u8, Letter, Change),
    /// Merges a pull request; the production job runs.
    Merge(u8),
    /// Closes a pull request without merging it; its cleanup runs.
    Close(u8),
    /// The daily cleanup runs.
    DailyCleanup,
    /// The last job runs again.
    RunAgain,
    /// The next job's request of this number (from 0) meets trouble.
    Trouble(u8, Trouble),
    /// A person makes a rule in the console of the tenant of this number,
    /// under the first name of an opentide rule.
    PersonCreates(u8, Letter),
    /// A person deletes a rule opentide deployed, in the console of the
    /// tenant of this number.
    PersonDeletes(u8, Letter),
    /// The deployment state is lost from the default branch.
    LoseState,
}

const CHANGES: [(&str, Change); 10] = [
    ("new", Change::New),
    ("edit", Change::Edit),
    ("edit live", Change::EditLive),
    ("toggle field", Change::ToggleField),
    ("disable", Change::Disable),
    ("retire", Change::Retire),
    ("delete file", Change::DeleteFile),
    ("rename 1", Change::Rename(1)),
    ("rename 2", Change::Rename(2)),
    ("rename 3", Change::Rename(3)),
];

/// The changes a platform that keeps a rule's name answers with another rule.
const REPLACING: [Change; 4] = [
    Change::Rename(1),
    Change::Rename(2),
    Change::Rename(3),
    Change::ToggleField,
];

const TROUBLES: [(&str, Trouble); 4] = [
    ("refused", Trouble::Refused),
    ("unanswered", Trouble::Unanswered),
    ("killed", Trouble::Killed),
    ("machine lost", Trouble::MachineLost),
];

/// The trouble [`draw`] never deals, so that a seed plays the history it
/// always did. Each history with an answer lost is played again with this one
/// in its place ([`behind_a_gateway`]).
pub const GATEWAY: &str = "gateway";

/// Every trouble a history's text can name.
fn troubles() -> impl Iterator<Item = (&'static str, Trouble)> {
    TROUBLES.into_iter().chain([(GATEWAY, Trouble::Gateway)])
}

/// *history* with a gateway's `504` where an answer is lost, when one is.
pub fn behind_a_gateway(history: &[Op]) -> Option<Vec<Op>> {
    let swap = |op: &Op| match *op {
        Op::Trouble(at, Trouble::Unanswered) => Op::Trouble(at, Trouble::Gateway),
        other => other,
    };
    let swapped: Vec<Op> = history.iter().map(swap).collect();
    (swapped != history).then_some(swapped)
}

fn word<T: PartialEq>(words: &[(&'static str, T)], wanted: &T) -> &'static str {
    let found = words.iter().find(|(_, value)| value == wanted);
    found.expect("every value has a word").0
}

fn meant<T: Copy>(words: &[(&str, T)], text: &str) -> Option<T> {
    let found = words.iter().find(|(word, _)| *word == text);
    found.map(|(_, value)| *value)
}

/// The word of *trouble*.
pub fn trouble(trouble: Trouble) -> &'static str {
    word(&troubles().collect::<Vec<_>>(), &trouble)
}

/// The word of every kind of step ([`Op::word`]).
pub fn words() -> impl Iterator<Item = &'static str> {
    let changes = CHANGES.iter().map(|(word, _)| *word);
    let changes = changes.filter(|word| !word.starts_with("rename "));
    let troubles = TROUBLES.iter().map(|(word, _)| *word);
    let others = [
        "rename",
        "merge",
        "close",
        "daily cleanup",
        "run again",
        "a person creates",
        "a person deletes",
        "lose the state",
    ];
    changes.chain(troubles).chain(others)
}

impl Op {
    /// The step's own word: a change's, a trouble's, else its [`Op::kind`].
    pub fn word(self) -> &'static str {
        match self {
            Self::Push(_, _, Change::Rename(_)) => "rename",
            Self::Push(_, _, change) => word(&CHANGES, &change),
            Self::Trouble(_, met) => trouble(met),
            _ => self.kind(),
        }
    }

    /// What the step does, without the pull request, the rule or the tenant
    /// it does it to.
    pub fn kind(self) -> &'static str {
        match self {
            Self::Push(_, _, change) => match change {
                Change::New => "new",
                Change::Edit | Change::EditLive | Change::ToggleField | Change::Rename(_) => "edit",
                Change::Disable | Change::Retire | Change::DeleteFile => word(&CHANGES, &change),
            },
            Self::Merge(_) => "merge",
            Self::Close(_) => "close",
            Self::DailyCleanup => "daily cleanup",
            Self::RunAgain => "run again",
            Self::Trouble(..) => "trouble",
            Self::PersonCreates(..) => "a person creates",
            Self::PersonDeletes(..) => "a person deletes",
            Self::LoseState => "lose the state",
        }
    }
}

impl std::fmt::Display for Op {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Push(slot, letter, change) => {
                write!(f, "push {slot}: {} {letter}", word(&CHANGES, change))
            }
            Self::Merge(slot) => write!(f, "merge {slot}"),
            Self::Close(slot) => write!(f, "close {slot}"),
            Self::DailyCleanup => write!(f, "daily cleanup"),
            Self::RunAgain => write!(f, "run again"),
            Self::Trouble(at, trouble) => {
                write!(f, "next job: request {at} {}", self::trouble(*trouble))
            }
            Self::PersonCreates(tenant, letter) => {
                write!(f, "a person creates {letter} on tenant {tenant}")
            }
            Self::PersonDeletes(tenant, letter) => {
                write!(f, "a person deletes {letter} on tenant {tenant}")
            }
            Self::LoseState => write!(f, "lose the state"),
        }
    }
}

/// The step a line of text says.
///
/// # Panics
///
/// It says none.
fn parse(line: &str) -> Op {
    let digit = |text: &str| text.parse::<u8>().ok();
    let letter = |text: &str| {
        let mut chars = text.chars();
        chars.next().map(Letter).filter(|_| chars.next().is_none())
    };
    let read = || {
        if let Some(rest) = line.strip_prefix("push ") {
            let (slot, change) = rest.split_once(": ")?;
            let (change, rule) = change.rsplit_once(' ')?;
            return Some(Op::Push(
                digit(slot)?,
                letter(rule)?,
                meant(&CHANGES, change)?,
            ));
        }
        if let Some(rest) = line.strip_prefix("next job: request ") {
            let (at, trouble) = rest.split_once(' ')?;
            let troubles: Vec<_> = troubles().collect();
            return Some(Op::Trouble(digit(at)?, meant(&troubles, trouble)?));
        }
        if let Some(rest) = line.strip_prefix("a person ") {
            let (did, tenant) = rest.split_once(" on tenant ")?;
            return match did.split_once(' ')? {
                ("creates", rule) => Some(Op::PersonCreates(digit(tenant)?, letter(rule)?)),
                ("deletes", rule) => Some(Op::PersonDeletes(digit(tenant)?, letter(rule)?)),
                _ => None,
            };
        }
        match line.split_once(' ')? {
            ("merge", slot) => Some(Op::Merge(digit(slot)?)),
            ("close", slot) => Some(Op::Close(digit(slot)?)),
            ("daily", "cleanup") => Some(Op::DailyCleanup),
            ("run", "again") => Some(Op::RunAgain),
            ("lose", "the state") => Some(Op::LoseState),
            _ => None,
        }
    };
    read().unwrap_or_else(|| panic!("no step of a history: {line:?}"))
}

/// The history *text* says, one step a line.
pub fn history(text: &str) -> Vec<Op> {
    let lines = text.lines().map(str::trim);
    lines.filter(|line| !line.is_empty()).map(parse).collect()
}

/// The text of *history*, as [`history`] reads it back.
pub fn text(history: &[Op]) -> String {
    let steps: Vec<String> = history.iter().map(ToString::to_string).collect();
    steps.join("\n") + "\n"
}

/// Numbers that look random and are the same for the same seed
/// (`splitmix64`).
struct Dice(u64);

impl Dice {
    /// The dice of *seed*, others for each *name* (FNV-1a).
    fn new(name: &str, seed: u64) -> Self {
        let hash = name.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
        });
        Self(hash ^ seed)
    }

    /// A number under *sides*.
    fn roll(&mut self, sides: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (mixed ^ (mixed >> 31)) % sides
    }

    fn small(&mut self, sides: u8) -> u8 {
        u8::try_from(self.roll(u64::from(sides))).expect("under sides")
    }

    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        let index = self.roll(from.len() as u64);
        from[usize::try_from(index).expect("under the length")]
    }
}

/// The kind of step of this *number*, each in turn, of the pull request and
/// the rule every history starts with. Trouble comes with a job to meet it,
/// and what production alone does to a rule with a production that has it.
fn dealt(dice: &mut Dice, number: u64, tenants: u8) -> Vec<Op> {
    let (slot, letter) = (1, Letter('a'));
    // A history starts with `new`.
    let words: Vec<&str> = words().filter(|word| *word != "new").collect();
    let index = number % words.len() as u64;
    let step = words[usize::try_from(index).expect("under the length")];
    if let Some(change) = meant(&CHANGES, step) {
        let push = Op::Push(slot, letter, change);
        return match change {
            Change::Disable | Change::Retire | Change::DeleteFile => {
                vec![Op::Merge(slot), push, Op::Merge(slot)]
            }
            _ => vec![push],
        };
    }
    if let Some(trouble) = meant(&TROUBLES, step) {
        let trouble = Op::Trouble(dice.small(2), trouble);
        return vec![trouble, Op::Push(slot, letter, Change::Edit)];
    }
    vec![match step {
        "rename" => Op::Push(slot, letter, Change::Rename(2 + dice.small(2))),
        "merge" => Op::Merge(slot),
        "close" => Op::Close(slot),
        "daily cleanup" => Op::DailyCleanup,
        "run again" => Op::RunAgain,
        "a person creates" => Op::PersonCreates(dice.small(tenants), letter),
        "a person deletes" => Op::PersonDeletes(dice.small(tenants), letter),
        "lose the state" => Op::LoseState,
        _ => unreachable!("no step of the word {step:?}"),
    }]
}

/// The history of *steps* steps that *seed* draws for *platform* and
/// *layout*. Two kinds of step are dealt, one after the other from history to
/// history, so that a run of a few plays every kind; the rest are drawn. A
/// step that would not apply is as likely as any: the world skips it.
///
/// Where a rule keeps its name ([`Platform::keeps_names`]), most steps are of
/// the first rule, and half the changes of it make it another: what goes wrong
/// there takes several of one rule in turn.
pub fn draw(platform: &Platform, layout: Layout, seed: u64, steps: usize) -> Vec<Op> {
    let dice = &mut Dice::new(&format!("{} {layout:?}", platform.id), seed);
    let tenants = u8::try_from(layout.tenants().len()).expect("a few tenants");
    let layouts = Layout::ALL.iter();
    let place = layouts.take_while(|other| **other != layout).count() as u64;
    // Every history starts with a rule to work on.
    let mut history = vec![Op::Push(1, Letter('a'), Change::New)];
    // Half the kinds apart: each layout plays every kind in nine histories.
    let number = seed + place;
    for number in [number, number + 9] {
        history.extend(dealt(dice, number, tenants));
    }
    while history.len() < steps {
        let first = platform.keeps_names && dice.roll(4) > 0;
        let slot = 1 + dice.small(if first { 2 } else { 3 });
        let letter = if first {
            Letter('a')
        } else {
            dice.pick(&Letter::ALL)
        };
        let step = match dice.roll(20) {
            0..=8 if first && dice.roll(2) == 0 => Op::Push(slot, letter, dice.pick(&REPLACING)),
            0..=8 => Op::Push(slot, letter, dice.pick(&CHANGES).1),
            9 if first => Op::Close(slot),
            9..=11 => Op::Merge(slot),
            12 => Op::Close(slot),
            13 => Op::DailyCleanup,
            14 | 15 => Op::RunAgain,
            16 | 17 => Op::Trouble(dice.small(platform.requests), dice.pick(&TROUBLES).1),
            18 => Op::PersonCreates(dice.small(tenants), letter),
            _ if dice.roll(3) == 0 => Op::LoseState,
            _ => Op::PersonDeletes(dice.small(tenants), letter),
        };
        let after_the_first = 1 + dice.roll(history.len() as u64);
        let mut at = usize::try_from(after_the_first).expect("a few steps");
        // Not between trouble and the job that meets it.
        if matches!(history[at - 1], Op::Trouble(..)) {
            at = history.len().min(at + 1);
        }
        history.insert(at, step);
    }
    history
}
