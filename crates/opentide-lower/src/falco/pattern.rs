//! Falco's patterns that no operator of the MIR reads, written as RE2: a glob
//! with a bracket, and a path prefix of `pmatch`.
//!
//! Verus: out of scope (rule 1): each function writes the pattern its name says

/// The text with every RE2 metacharacter escaped.
fn escaped(text: &str, into: &mut String) {
    for c in text.chars() {
        if r"\.+*?()|[]{}^$".contains(c) {
            into.push('\\');
        }
        into.push(c);
    }
}

/// The members of a `[...]` of `fnmatch` that starts at the head of `rest`,
/// written as an RE2 class, and how many bytes it takes; `None` where it does
/// not end, and `[` is then a character.
fn class(rest: &str, path: bool) -> Option<(String, usize)> {
    let mut chars = rest.char_indices().skip(1).peekable();
    let negated = matches!(chars.peek(), Some((_, '!' | '^')));
    if negated {
        chars.next();
    }
    let mut made = String::from(if negated { "[^" } else { "[" });
    let mut first = true;
    while let Some((at, c)) = chars.next() {
        match c {
            ']' if !first => {
                if negated && path {
                    made.push('/');
                }
                made.push(']');
                return Some((made, at + 1));
            }
            // A named class, such as `[:alpha:]`, is RE2's too.
            '[' if rest.get(at..)?.starts_with("[:") => {
                let end = at + rest.get(at..)?.find(":]")? + 2;
                made.push_str(rest.get(at..end)?);
                while chars.peek().is_some_and(|(next, _)| *next < end) {
                    chars.next();
                }
            }
            '\\' => {
                let (_, next) = chars.next()?;
                made.push('\\');
                made.push(next);
            }
            '[' | ']' | '^' => {
                made.push('\\');
                made.push(c);
            }
            _ => made.push(c),
        }
        first = false;
    }
    None
}

/// A glob of `fnmatch` as a pattern for a whole text; in a `path`, its wildcards
/// stay within one component.
fn glob(pattern: &str, path: bool, into: &mut String) {
    let (any, one) = if path { ("[^/]*", "[^/]") } else { (".*", ".") };
    let mut rest = pattern;
    while let Some(c) = rest.chars().next() {
        let mut taken = c.len_utf8();
        match c {
            '*' => {
                into.push_str(any);
                // One run of `*` is one.
                taken = rest.len() - rest.trim_start_matches('*').len();
            }
            '?' => into.push_str(one),
            '\\' => {
                if let Some(next) = rest.chars().nth(1) {
                    escaped(next.encode_utf8(&mut [0; 4]), into);
                    taken += next.len_utf8();
                } else {
                    into.push_str(r"\\");
                }
            }
            '[' => {
                if let Some((made, len)) = class(rest, path) {
                    into.push_str(&made);
                    taken = len;
                } else {
                    into.push_str(r"\[");
                }
            }
            _ => escaped(c.encode_utf8(&mut [0; 4]), into),
        }
        rest = rest.get(taken..).unwrap_or_default();
    }
}

/// A glob as RE2, with the flag `s`: its wildcards take line breaks too.
pub(super) fn of_glob(pattern: &str) -> String {
    let mut made = String::new();
    glob(pattern, false, &mut made);
    made
}

/// The paths under `prefix` as `pmatch` has them: its components are the first
/// of the path's, and empty ones do not count. `None` for a prefix with no
/// component, which is over every path.
pub(super) fn under(prefix: &str) -> Option<String> {
    let mut made = String::from("/*");
    let mut any = false;
    for component in prefix.split('/').filter(|c| !c.is_empty()) {
        if any {
            made.push_str("/+");
        }
        if component.contains(['*', '?', '[']) {
            glob(component, true, &mut made);
        } else {
            escaped(component, &mut made);
        }
        any = true;
    }
    made.push_str("(/.*)?");
    any.then_some(made)
}

/// Whether RE2 in POSIX mode refuses a pattern that RE2 otherwise takes: a Perl
/// class, a word boundary or a group with options.
pub(super) fn beyond_posix(pattern: &str) -> bool {
    let mut chars = pattern.chars();
    let mut last = ' ';
    while let Some(c) = chars.next() {
        if c == '\\' {
            if chars
                .next()
                .is_some_and(|next| "dswDSWbBpPAzQ".contains(next))
            {
                return true;
            }
            last = ' ';
            continue;
        }
        if last == '(' && c == '?' {
            return true;
        }
        last = c;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{beyond_posix, of_glob, under};

    #[test]
    fn a_glob_is_fnmatch_without_path_names() {
        assert_eq!(of_glob("/home/*/.ssh/?"), r"/home/.*/\.ssh/.");
        assert_eq!(of_glob("a[!b-d]**"), "a[^b-d].*");
        assert_eq!(of_glob(r"a\*[x"), r"a\*\[x");
        assert_eq!(of_glob("[[:digit:]]z"), "[[:digit:]]z");
    }

    #[test]
    fn a_path_prefix_takes_whole_components() {
        assert_eq!(under("/var//run/").as_deref(), Some("/*var/+run(/.*)?"));
        assert_eq!(under("/usr/lib*").as_deref(), Some("/*usr/+lib[^/]*(/.*)?"));
        assert_eq!(under("/"), None);
    }

    #[test]
    fn perl_syntax_is_beyond_posix() {
        assert!(beyond_posix(r"\d+"));
        assert!(beyond_posix("(?i)a"));
        assert!(!beyond_posix(r"a\.\\d[0-9]+"));
    }
}
