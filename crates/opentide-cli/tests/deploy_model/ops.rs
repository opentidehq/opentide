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

const TROUBLES: [(&str, Trouble); 4] = [
    ("refused", Trouble::Refused),
    ("unanswered", Trouble::Unanswered),
    ("killed", Trouble::Killed),
    ("machine lost", Trouble::MachineLost),
];

fn word<T: PartialEq>(words: &[(&'static str, T)], wanted: &T) -> &'static str {
    let found = words.iter().find(|(_, value)| value == wanted);
    found.expect("every value has a word").0
}

fn meant<T: Copy>(words: &[(&str, T)], text: &str) -> Option<T> {
    let found = words.iter().find(|(word, _)| *word == text);
    found.map(|(_, value)| *value)
}

impl Op {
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
                write!(f, "next job: request {at} {}", word(&TROUBLES, trouble))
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
            return Some(Op::Trouble(digit(at)?, meant(&TROUBLES, trouble)?));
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
pub struct Dice(u64);

impl Dice {
    /// The dice of *seed*.
    pub fn new(seed: u64) -> Self {
        Self(seed)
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

/// A history of *steps* steps drawn from *dice*. A step that would not apply
/// is as likely as any: the world skips it.
pub fn draw(dice: &mut Dice, layout: Layout, steps: usize) -> Vec<Op> {
    let tenants = u8::try_from(layout.tenants().len()).expect("a few tenants");
    // Every history starts with a rule to work on.
    let mut history = vec![Op::Push(1, Letter('a'), Change::New)];
    while history.len() < steps {
        let slot = 1 + dice.small(3);
        let letter = dice.pick(&Letter::ALL);
        history.push(match dice.roll(20) {
            0..=8 => Op::Push(slot, letter, dice.pick(&CHANGES).1),
            9..=11 => Op::Merge(slot),
            12 => Op::Close(slot),
            13 => Op::DailyCleanup,
            14 | 15 => Op::RunAgain,
            16 | 17 => Op::Trouble(dice.small(6), dice.pick(&TROUBLES).1),
            18 => Op::PersonCreates(dice.small(tenants), letter),
            _ if dice.roll(3) == 0 => Op::LoseState,
            _ => Op::PersonDeletes(dice.small(tenants), letter),
        });
    }
    history
}
