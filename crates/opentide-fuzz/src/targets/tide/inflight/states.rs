//! The change states the CI job writes (`--change-states`; deployment-state,
//! "Folding into the shards", 1.24): what the file says of a change is what
//! JSON says, and a key written twice at any depth is refused.

use opentide_workspace::state::fold::{ChangeStates, Merged};
use opentide_workspace::state::inflight::{Change, Forge};
use serde_json::Value;

use super::{Verdict, ensure, hold};
use crate::generate::Draw;
use crate::generate::inflight::{self, FORGES, Facts};

/// The change `number` on the forge named `forge`.
fn change(forge: &str, number: u64) -> Option<Change> {
    Some(Change {
        forge: Forge::parse(forge)?,
        number,
        url: "https://example.org".to_owned(),
        version: Some(1),
        recorded_at: "2026-12-20T10:00:00Z".to_owned(),
        merged: false,
    })
}

fn merged(state: &str) -> Merged {
    match state {
        "merged" => Merged::MergedIntoDefault,
        "open" => Merged::Open,
        "closed" => Merged::Closed,
        _ => Merged::Unknown,
    }
}

pub(super) fn run(draw: &mut Draw<'_, '_>) {
    let facts = inflight::facts(draw);
    hold(
        "inflight_states",
        as_drawn(&facts, &ChangeStates::parse(&facts.text)),
    );
    hold("inflight_states", as_json_reads(&facts.text));
    let broken = inflight::broken_states(draw, &facts);
    hold(
        "inflight_states",
        refused(&broken, &ChangeStates::parse(&broken)),
    );
}

/// The file reads, and answers each change as it was drawn, one it does not
/// name [`Merged::Unknown`].
fn as_drawn(facts: &Facts, read: &Result<ChangeStates, String>) -> Verdict {
    let states = read
        .as_ref()
        .map_err(|error| format!("a states file is refused: {error}\n{}", facts.text))?;
    for (at, forge) in FORGES.iter().enumerate() {
        for number in 1..=4 {
            let drawn = facts
                .states
                .iter()
                .find(|(of, held, _)| (*of, *held) == (at, number))
                .map_or("", |(_, _, state)| *state);
            let said = change(forge, number).map(|change| states.ask(&change));
            ensure(said == Some(merged(drawn)), || {
                format!(
                    "{forge} {number} is {said:?}, not {drawn:?}:\n{}",
                    facts.text
                )
            })?;
        }
    }
    Ok(())
}

fn refused(text: &str, read: &Result<ChangeStates, String>) -> Verdict {
    ensure(read.is_err(), || {
        format!("a broken states file reads as {read:?}:\n{text}")
    })
}

/// What reads as a states file is, in `serde_json`'s reading of the same
/// text, an object of forges, each an object of numbers with one of the three
/// states, which the file answers.
pub(super) fn as_json_reads(text: &str) -> Verdict {
    let Ok(states) = ChangeStates::parse(text) else {
        return Ok(());
    };
    agrees(text, &|change| states.ask(change))
}

fn agrees(text: &str, ask: &dyn Fn(&Change) -> Merged) -> Verdict {
    let value: Value =
        serde_json::from_str(text).map_err(|error| format!("reads what is no JSON: {error}"))?;
    let forges = value
        .as_object()
        .ok_or_else(|| format!("reads what is no object: {text}"))?;
    for (forge, changes) in forges {
        let changes = changes
            .as_object()
            .ok_or_else(|| format!("reads {forge} as an object: {text}"))?;
        for (number, state) in changes {
            let said = number
                .parse()
                .ok()
                .and_then(|number| change(forge, number))
                .map(|change| ask(&change));
            let state = state.as_str().unwrap_or_default();
            ensure(
                said.is_some_and(|said| said == merged(state) && said != Merged::Unknown),
                || format!("{forge}.{number} is {state:?}, and reads as {said:?}: {text}"),
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_states_file_read_wrongly_is_seen() {
        let facts = Facts {
            states: vec![(1, 2, "merged"), (1, 3, "open")],
            text: r#"{"github": {"2": "merged", "3": "open"}}"#.to_owned(),
            answers: Vec::new(),
            tip_version: None,
        };
        let parse = ChangeStates::parse;
        assert_eq!(as_drawn(&facts, &parse(&facts.text)), Ok(()));
        assert!(as_drawn(&facts, &parse("{}")).is_err());
        assert!(
            as_drawn(
                &facts,
                &parse(r#"{"github": {"2": "merged", "3": "open", "4": "open"}}"#)
            )
            .is_err()
        );
        assert!(as_drawn(&facts, &Err("no".into())).is_err());
        assert!(refused("{}", &parse("{}")).is_err());
        assert_eq!(refused("[]", &parse("[]")), Ok(()));
    }

    #[test]
    fn an_answer_json_does_not_give_is_seen() {
        let open = r#"{"gitlab": {"7": "open"}}"#;
        assert_eq!(agrees(open, &|_| Merged::Open), Ok(()));
        assert!(agrees(open, &|_| Merged::Closed).is_err());
        assert!(agrees(r#"{"gitlab": {"7": "odd"}}"#, &|_| Merged::Unknown).is_err());
        assert!(agrees(r#"{"gitea": {"7": "open"}}"#, &|_| Merged::Open).is_err());
        assert!(agrees(r#"{"gitlab": 7}"#, &|_| Merged::Open).is_err());
        assert!(agrees("[]", &|_| Merged::Open).is_err());
        assert!(agrees("{", &|_| Merged::Open).is_err());
    }
}
