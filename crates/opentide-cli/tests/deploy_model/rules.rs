//! The rules of a history: what a file of the repository says, and the
//! changes a pull request makes to it.

use std::collections::BTreeMap;

/// A rule, by its letter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Letter(pub char);

impl Letter {
    /// The letters a random history draws from: few, so that pull requests
    /// meet on the same rule.
    pub const ALL: [Self; 2] = [Self('a'), Self('b')];

    /// Its `metadata.uuid`.
    pub fn uuid(self) -> String {
        format!("00000000-0000-4000-8099-0000000000{:x}", u32::from(self.0))
    }

    /// The letter whose uuid is *uuid*.
    pub fn of(uuid: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|letter| letter.uuid() == uuid)
    }

    /// Its file in the rules folder.
    pub fn file(self) -> String {
        format!("rule-{}.yaml", self.0)
    }
}

impl std::fmt::Display for Letter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// The status of a rule, of opentide's default set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// Deployed by pull requests; a merge promotes it to `Production`.
    Development,
    /// Deployed from the default branch.
    Production,
    /// Kept on the tenant, turned off, from the default branch.
    Disabled,
    /// Deleted from the tenant, from the default branch.
    Removed,
}

impl Status {
    const ALL: [Self; 4] = [
        Self::Development,
        Self::Production,
        Self::Disabled,
        Self::Removed,
    ];

    /// Its name in the file.
    pub fn name(self) -> &'static str {
        match self {
            Self::Development => "DEVELOPMENT",
            Self::Production => "PRODUCTION",
            Self::Disabled => "DISABLED",
            Self::Removed => "REMOVED",
        }
    }
}

/// What a rule's file says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    /// Which rule.
    pub letter: Letter,
    /// Which of its names it has, from 1.
    pub name: u8,
    /// How often its query changed.
    pub query: u32,
    /// Whether the platform block sets its optional field.
    pub optional: bool,
    /// Its status.
    pub status: Status,
    /// Its `metadata.version`, one more with each change.
    pub version: u32,
}

impl Rule {
    fn new(letter: Letter) -> Self {
        Self {
            letter,
            name: 1,
            query: 1,
            optional: true,
            status: Status::Development,
            version: 1,
        }
    }

    /// Its `name`.
    pub fn title(&self) -> String {
        title(self.letter, self.name)
    }

    /// Its file, with *block* its platform's block after the `status`.
    pub fn yaml(&self, platform: &str, block: &str) -> String {
        format!(
            "name: {}\nmetadata:\n  uuid: {}\n  schema: rule::1.0\n  version: {}\n  created: \
             2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Finds a \
             process.\nresponse:\n  alert_severity: High\nconfigurations:\n  {platform}:\n    \
             status: {}\n{block}",
            self.title(),
            self.letter.uuid(),
            self.version,
            self.status.name(),
        )
    }

    /// The status the text of a rule file holds.
    pub fn status_of(yaml: &str) -> Status {
        let written = yaml
            .lines()
            .find_map(|line| line.trim().strip_prefix("status: "));
        Status::ALL
            .into_iter()
            .find(|status| Some(status.name()) == written)
            .unwrap_or_else(|| panic!("no known status in:\n{yaml}"))
    }
}

/// The name of *letter*'s rule after `rename … to` *number*.
pub fn title(letter: Letter, number: u8) -> String {
    let letter = letter.0.to_ascii_uppercase();
    match number {
        1 => format!("Rule {letter}"),
        _ => format!("Rule {letter} {number}"),
    }
}

/// The rule files of a branch.
pub type Files = BTreeMap<Letter, Rule>;

/// What a push to a pull request does to one rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    /// Adds the rule's file.
    New,
    /// Changes the query, for a preview.
    Edit,
    /// Changes the query of a rule that stays in production, with no preview.
    EditLive,
    /// Adds the platform block's optional field, or takes it out.
    ToggleField,
    /// Gives it its name of this number.
    Rename(u8),
    /// Sets the status that turns it off.
    Disable,
    /// Sets the status that deletes it.
    Retire,
    /// Deletes its file.
    DeleteFile,
}

impl Change {
    /// The rule after this change to *before*, the rule's file when there is
    /// one: `None` for no file. `Err` when the change does not apply.
    pub fn after(self, letter: Letter, before: Option<&Rule>) -> Result<Option<Rule>, NotNow> {
        let Some(rule) = before else {
            return match self {
                Self::New => Ok(Some(Rule::new(letter))),
                _ => Err(NotNow),
            };
        };
        let mut rule = rule.clone();
        rule.version += 1;
        match self {
            Self::New => return Err(NotNow),
            Self::DeleteFile => return Ok(None),
            Self::Disable => rule.status = Status::Disabled,
            Self::Retire => rule.status = Status::Removed,
            Self::Edit | Self::EditLive => rule.query += 1,
            Self::ToggleField => rule.optional = !rule.optional,
            Self::Rename(number) if number != rule.name => rule.name = number,
            Self::Rename(_) => return Err(NotNow),
        }
        match self {
            Self::Disable | Self::Retire => {}
            Self::EditLive => rule.status = Status::Production,
            _ => rule.status = Status::Development,
        }
        Ok(Some(rule))
    }
}

/// The step does not apply where the history stands, and is skipped: so a
/// history keeps its meaning when any other step is dropped from it.
#[derive(Clone, Copy, Debug)]
pub struct NotNow;
