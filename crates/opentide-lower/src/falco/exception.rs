//! What Falco writes into the condition of a rule for one of its exceptions
//! (`build_rule_exception_infos` in `rule_loader_compiler.cpp`).
use opentide_falco::exceptions::{Exception, Item, Strs};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Wrote, exception_text};
use crate::form::Why;

verus! {

/// Whether that is what Falco writes.
pub open spec fn is_wrote(r: Result<Option<String>, Why>, of: Wrote) -> bool {
    match of {
        Wrote::Nothing => r matches Ok(None),
        Wrote::Refused => r == Err::<Option<String>, Why>(Why::Closed),
        Wrote::NotGiven => r == Err::<Option<String>, Why>(Why::Unresolved),
        Wrote::Text(text) => r matches Ok(Some(it)) && it@ == text,
    }
}

} // verus!

/// An item as Falco writes it: in quotes when it has a blank.
fn quoted(item: &str) -> String {
    if item.contains(' ') && !item.starts_with(['"', '\'']) {
        format!("\"{item}\"")
    } else {
        item.to_owned()
    }
}

fn scalar(item: &Item) -> Option<&str> {
    match item {
        Item::Scalar(of) => Some(of),
        Item::List(_) => None,
    }
}

/// The text Falco's `build_rule_exception_infos` makes of an exception, or that
/// it adds nothing to the condition.
///
/// # Errors
///
/// `Closed` where Falco refuses the rule for it, and `Unresolved` where it adds
/// values to an exception that nobody gave.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        is_wrote(r, exception_text(*exception)),
)]
pub(super) fn written(exception: &Exception) -> Result<Option<String>, Why> {
    let Some(fields) = exception.fields.as_ref() else {
        let nothing = exception.values.is_empty();
        return if nothing {
            Ok(None)
        } else {
            Err(Why::Unresolved)
        };
    };
    let trimmed = |comp: &String| comp.trim_matches([' ', '\t', '\r', '\n']).to_owned();
    let comps: Vec<String> = match (&exception.comps, fields) {
        (Some(Strs::One(of)), _) => vec![trimmed(of)],
        (Some(Strs::Many(_)), Strs::One(_)) => return Err(Why::Closed),
        (Some(Strs::Many(of)), Strs::Many(_)) => of.iter().map(trimmed).collect(),
        (None, Strs::One(_)) => vec!["in".to_owned()],
        (None, Strs::Many(of)) => vec!["=".to_owned(); of.len()],
    };
    let takes_list =
        |comp: &str| comp.contains(' ') || matches!(comp, "in" | "pmatch" | "intersects");
    let texts = |of: &[Item]| -> Result<Vec<String>, Why> {
        of.iter()
            .map(|item| scalar(item).map(quoted).ok_or(Why::Closed))
            .collect()
    };
    match fields {
        Strs::One(field) => {
            let comp = comps.first().ok_or(Why::Closed)?;
            if !takes_list(comp) {
                return Err(Why::Closed);
            }
            let values = texts(&exception.values)?;
            Ok((!values.is_empty()).then(|| format!("({field} {comp} ({}))", values.join(", "))))
        }
        Strs::Many(fields) => {
            if comps.len() != fields.len() {
                return Err(Why::Closed);
            }
            let mut rows = Vec::new();
            for row in &exception.values {
                let Item::List(items) = row else {
                    return Err(Why::Closed);
                };
                if items.len() != fields.len() {
                    return Err(Why::Closed);
                }
                let mut checks = Vec::new();
                for ((field, comp), item) in fields.iter().zip(&comps).zip(items) {
                    let value = match item {
                        Item::List(of) => format!("({})", texts(of)?.join(", ")),
                        Item::Scalar(of) if takes_list(comp) && !of.starts_with('(') => {
                            format!("({of})")
                        }
                        Item::Scalar(of) if takes_list(comp) => of.clone(),
                        Item::Scalar(of) => quoted(of),
                    };
                    checks.push(format!("{field} {comp} {value}"));
                }
                rows.push(format!("({})", checks.join(" and ")));
            }
            Ok((!rows.is_empty()).then(|| format!("({})", rows.join(" or "))))
        }
    }
}
