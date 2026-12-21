//! `spl_datamodel_value`: a literal compared with a CIM field whose values the
//! catalogue lists, and is not one of them (a hint).
//!
//! `Authentication.action=sucess` after `tstats ... from
//! datamodel=Authentication`: CIM lists `success`, `failure`, `pending` and
//! `error`. The values are recommendations (`reply_code=NXDOMAIN`), so the
//! finding is a **hint**, and only where a reader would want it:
//!
//! - the literal is a near miss of a listed value (`sucess`), or
//! - the field is one of [`NARROW`], a short enumeration CIM states as the
//!   whole set (`action` of the datasets that block or allow, `severity`),
//!   where a different value is worth a second look.
//!
//! A value that matches a listed one, case apart, is fine. A wildcard, a
//! token (`$x$`), a macro and a list (`IN (...)`) are never checked, nor a
//! field with no values in the catalogue.
//!
//! Verus: out of scope (rule 1): a hint over CIM's recommended values: no exact spec ("a good suggestion"), held by unit tests and the ESCU corpus.

use super::{Diagnostic, LineIndex, Model, Prefix, cut, near_miss, range, split_field};
use crate::scan::skip_ws_and_comments;
use opentide_core::{Severity, codes};

/// `(dataset, field)` pairs whose catalogue values are CIM's whole
/// enumeration: any other literal is worth a hint, not only a near miss.
/// Every pair has values in the catalogue (a test holds it): CIM's manual
/// names `action` values for Change and Endpoint.Processes too, but the
/// pinned `pytest-splunk-addon` files list none, so they are not here.
pub(super) const NARROW: &[(&str, &str)] = &[
    ("Authentication.Authentication", "action"),
    ("Network_Traffic.All_Traffic", "action"),
    ("Endpoint.Filesystem", "action"),
    ("Endpoint.Registry", "action"),
    ("Alerts.Alerts", "severity"),
    ("Intrusion_Detection.IDS_Attacks", "severity"),
];

/// The hints for the `Prefix.field=literal` comparisons of one stage: its
/// field tokens that are not a data model reference, and the stage's end.
pub(super) fn collect(
    source: &str,
    end: usize,
    tokens: &[(usize, usize)],
    prefixes: &[Prefix],
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    // Most models list no values: nothing to read in their stages.
    if !prefixes.iter().any(|p| p.model.lists_values()) {
        return;
    }
    let bytes = source.as_bytes();
    for &(tok_start, tok_end) in tokens {
        // Most tokens are not compared with a literal: read the next byte first
        // (a comment, which `literal_after` skips, starts with a backtick).
        let next = bytes
            .get(tok_end..end)
            .and_then(|rest| rest.iter().find(|b| !b.is_ascii_whitespace()));
        if !matches!(next, Some(b'=' | b'!' | b'`')) {
            continue;
        }
        let Some(value) = literal_after(source, tok_end, end) else {
            continue;
        };
        if let Some(diag) = check(source, (tok_start, tok_end), value, prefixes, lines) {
            out.push(diag);
        }
    }
}

/// The literal of `= value` or `!= value` after `at`: its span, without the
/// quotes, or `None` for any other operator or a value that is not a plain
/// literal (a wildcard, a token, a macro, a list).
fn literal_after(source: &str, at: usize, end: usize) -> Option<(usize, usize)> {
    let bytes = source.as_bytes();
    let mut i = skip_ws_and_comments(source, at, end);
    if bytes.get(i) == Some(&b'!') {
        i += 1;
    }
    if i >= end || bytes[i] != b'=' || bytes.get(i + 1) == Some(&b'=') {
        return None;
    }
    let i = skip_ws_and_comments(source, i + 1, end);
    let first = *bytes.get(i).filter(|_| i < end)?;
    let (from, to) = if first == b'"' || first == b'\'' {
        let close = crate::hidden::quote_end_at(source, i, end);
        // An unterminated quote has no closing quote to cut.
        if close <= i + 1 || bytes.get(close - 1) != Some(&first) {
            return None;
        }
        (i + 1, close - 1)
    } else {
        let mut j = i;
        while j < end
            && !matches!(
                bytes[j],
                b' ' | b'\t'
                    | b'\r'
                    | b'\n'
                    | b')'
                    | b','
                    | b'|'
                    | b'"'
                    | b'\''
                    | b'`'
                    | b'('
                    | b'['
            )
        {
            j += 1;
        }
        (i, j)
    };
    let literal = cut(source, from, to);
    if literal.is_empty() || literal.contains(['*', '$', '`', '\\']) || literal != literal.trim() {
        return None;
    }
    Some((from, to))
}

/// The hint for one comparison, when the field has values and the literal is
/// one of the cases above.
fn check(
    source: &str,
    (start, end): (usize, usize),
    (value_start, value_end): (usize, usize),
    prefixes: &[Prefix],
    lines: &LineIndex<'_>,
) -> Option<Diagnostic> {
    let token = cut(source, start, end);
    let split = split_field(token, prefixes)?;
    let field = split.field;
    // The dataset the name reads: the last child dataset it names, else the
    // alias when that is a dataset (`Filtering.filter_action`), else the root.
    let target = split.parent;
    let (row, listed) = listed_values(split.prefix.model, target, &split.prefix.root, field)?;
    let literal = cut(source, value_start, value_end);
    if listed.iter().any(|v| v.eq_ignore_ascii_case(literal)) {
        return None;
    }
    let near = near_miss(literal, listed.iter().map(String::as_str), true);
    let narrow = NARROW.iter().any(|&(d, f)| d == row.name && f == field);
    if near.is_none() && !narrow {
        return None;
    }
    let expected = listed.join(", ");
    let message = match near {
        Some(best) => format!(
            "`{literal}` is not a value CIM expects for `{field}` of {} ({expected}); did you mean `{best}`?",
            row.name
        ),
        None => format!(
            "`{literal}` is not a value CIM expects for `{field}` of {} ({expected}); add-ons may emit others",
            row.name
        ),
    };
    let diag = Diagnostic::information(
        codes::SPL_DATAMODEL_VALUE,
        message,
        range(lines, value_start, value_end),
    )
    .with_severity(Severity::Hint);
    Some(match near {
        Some(best) => diag.with_suggestion(best),
        None => diag,
    })
}

/// The values the catalogue lists for `field`, from the dataset `target` or
/// the nearest ancestor of it that lists some, in the tree of `root`.
fn listed_values<'m>(
    model: &'m Model,
    target: &str,
    root: &str,
    field: &str,
) -> Option<(&'m crate::DatamodelRow, &'m [String])> {
    let target = model
        .dataset(target)
        .filter(|d| d.prefix == root)
        .or_else(|| model.roots().find(|d| d.prefix == root))?;
    let lineage = target.lineage();
    let mut best: Option<(&crate::DatamodelRow, &[String])> = None;
    for d in &model.datasets {
        let l = d.lineage();
        let ancestor = lineage == l || lineage.strip_prefix(l).is_some_and(|r| r.starts_with('.'));
        if !ancestor {
            continue;
        }
        if let Some(values) = d.values.get(field)
            && best.is_none_or(|(b, _)| b.lineage().len() < l.len())
        {
            best = Some((d, values.as_slice()));
        }
    }
    best
}

#[cfg(test)]
mod tests {
    use super::literal_after;

    /// The literal of `= value`, without its quotes; an opening quote alone is none.
    ///
    /// An opening quote alone is refused before its span is cut: read past it, the span would
    /// run backwards (`cut`'s precondition, a debug assertion), and only `cut`'s empty answer for
    /// a reversed span would turn it into `None` in a release build (#4165).
    #[test]
    fn a_lone_opening_quote_is_no_literal() {
        let quoted = "= \"ab\"";
        assert_eq!(literal_after(quoted, 0, quoted.len()), Some((3, 5)));
        assert_eq!(literal_after("=ab", 0, 3), Some((1, 3)));
        assert_eq!(literal_after("= \"", 0, 3), None);
        assert_eq!(literal_after("=\"", 0, 2), None);
    }
}
