//! What the lowering makes of the texts of the plain tree: patterns and lengths
//! of time.
//!
//! Verus: pending #5245

pub(super) use opentide_cql::reading::is_number;

/// What a pattern of a filter asks: `*` is any run of characters and cannot be
/// escaped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Pattern {
    /// Only that there is a value.
    Any,
    /// The whole text.
    Exact(String),
    /// The start.
    Prefix(String),
    /// The end.
    Suffix(String),
    /// A part.
    Contains(String),
    /// A glob in which `\` is written `\\`.
    Glob(String),
}

/// How a pattern is read.
pub(super) fn pattern(of: &str) -> Pattern {
    if !of.contains('*') {
        return Pattern::Exact(of.to_owned());
    }
    let core = of.trim_matches('*');
    if core.is_empty() {
        return Pattern::Any;
    }
    let (open, closed) = (of.starts_with('*'), of.ends_with('*'));
    if core.contains('*') {
        return Pattern::Glob(glob(of));
    }
    match (open, closed) {
        (true, true) => Pattern::Contains(core.to_owned()),
        (true, false) => Pattern::Suffix(core.to_owned()),
        _ => Pattern::Prefix(core.to_owned()),
    }
}

/// A pattern as a glob of the module, in which `\` escapes.
pub(super) fn glob(of: &str) -> String {
    of.replace('\\', "\\\\")
}

/// A length of time as CQL writes one (`5m`, `1day`, `2 h`), in seconds.
pub(super) fn seconds(of: &str) -> Option<i64> {
    let of = of.trim();
    let digits = of.len() - of.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let count: i64 = of.get(..digits)?.parse().ok()?;
    let unit = of.get(digits..)?.trim().to_ascii_lowercase();
    let size = match unit.as_str() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hour" | "hours" => 3600,
        "d" | "day" | "days" => 86_400,
        "w" | "week" | "weeks" => 604_800,
        _ => return None,
    };
    count.checked_mul(size).filter(|s| *s > 0)
}

#[cfg(test)]
mod tests {
    use opentide_cql::reading::unquote;

    use super::*;

    #[test]
    fn a_string_keeps_the_backslashes_a_pattern_needs() {
        assert_eq!(unquote(r#""a\\db\d \"c\" \t""#), "a\\db\\d \"c\" \t");
        assert_eq!(unquote(r#""\x41\u00e9\xZZ""#), "Aé\\xZZ");
        assert_eq!(unquote("bare"), "bare");
    }

    #[test]
    fn a_star_is_the_only_wildcard() {
        assert_eq!(pattern("a?"), Pattern::Exact("a?".to_owned()));
        assert_eq!(pattern("**"), Pattern::Any);
        assert_eq!(pattern("a**"), Pattern::Prefix("a".to_owned()));
        assert_eq!(pattern("*a"), Pattern::Suffix("a".to_owned()));
        assert_eq!(pattern("*a*"), Pattern::Contains("a".to_owned()));
        assert_eq!(pattern(r"a*\b"), Pattern::Glob(r"a*\\b".to_owned()));
    }

    #[test]
    fn a_number_is_digits_and_no_more() {
        for yes in ["1", "-2.5", "+3e4", "007"] {
            assert!(is_number(yes), "{yes}");
        }
        for no in ["", "1.", ".5", "1.2.3", "inf", "nan", "0x1", "1_0"] {
            assert!(!is_number(no), "{no}");
        }
    }
}
