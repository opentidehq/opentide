//! The attributes the migration writes, and the ones it moves.

use super::source::Source;
use verus_syn::{Attribute, Meta};

/// The widest line a one-line attribute may take.
const WIDTH: usize = 100;

/// What an attribute of a `verus!` item becomes.
pub enum Kind {
    /// A doc comment: stays where it is, and the new attributes follow it.
    Doc,
    /// Another attribute: stays.
    Keep,
    /// `#[verifier::name(args)]`, which `#[verus_verify(name(args))]` says.
    Verify(String),
    /// `#[verifier::name(args)]` that `#[verus_verify(..)]` has no argument
    /// for: `#[cfg_attr(verus_keep_ghost, verifier::name(args))]` says it, and
    /// a normal build never sees it.
    Cfg(String),
    /// A `#[verifier::..]` or `#[verus::..]` attribute the tool cannot write
    /// outside `verus!`.
    Blocked(String),
}

/// Classifies one attribute.
pub fn classify(source: &Source<'_>, attr: &Attribute) -> Kind {
    let path = attr.path();
    let names: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    match names.first().map(String::as_str) {
        Some("doc") if names.len() == 1 => Kind::Doc,
        Some("verifier") if names.len() == 2 => match names[1].as_str() {
            "external_body" | "external" | "external_derive" | "ext_equal" | "spinoff_prover" => {
                Kind::Verify(names[1].clone())
            }
            "reject_recursive_types"
            | "reject_recursive_types_in_ground_variants"
            | "accept_recursive_types" => match &attr.meta {
                Meta::List(list) => {
                    let args = list.tokens.to_string().replace(' ', "");
                    Kind::Verify(format!("{}({args})", names[1]))
                }
                _ => Kind::Verify(names[1].clone()),
            },
            "rlimit" => match &attr.meta {
                Meta::List(list) => {
                    let args = list.tokens.to_string().replace(' ', "");
                    Kind::Verify(format!("rlimit({args})"))
                }
                _ => Kind::Blocked("#[verifier::rlimit] without an argument".into()),
            },
            other => match &attr.meta {
                Meta::Path(_) | Meta::List(_) => {
                    let text = source.slice(&source.range(attr).unwrap_or(0..0));
                    match text
                        .strip_prefix("#[")
                        .and_then(|rest| rest.strip_suffix(']'))
                    {
                        Some(inner) if !text.contains("//") => {
                            Kind::Cfg(format!("#[cfg_attr(verus_keep_ghost, {})]", inner.trim()))
                        }
                        _ => Kind::Blocked(format!("#[verifier::{other}]")),
                    }
                }
                Meta::NameValue(_) => Kind::Blocked(format!("#[verifier::{other}]")),
            },
        },
        Some("verifier" | "verus") => {
            Kind::Blocked(source.slice(&source.range(attr).unwrap_or(0..0)).into())
        }
        _ => Kind::Keep,
    }
}

/// `#[verus_verify(a, b)]`, or `#[verus_verify]` for none.
pub fn verus_verify(args: &[String]) -> String {
    if args.is_empty() {
        "#[verus_verify]".to_string()
    } else {
        format!("#[verus_verify({})]", args.join(", "))
    }
}

/// An attribute holding a contract: `open` up to its arguments, `close`
/// after them, the clauses `region` (the original lines, as written) and an
/// optional leading pattern (`r =>`).
///
/// A short contract is one line; a longer one keeps its lines, each as it was
/// indented, between the two ends.
pub fn contract_attr(
    open: &str,
    close: &str,
    pattern: Option<&str>,
    region: &str,
    indent: &str,
) -> String {
    let prefix = pattern.map_or(String::new(), |p| format!("{p} => "));
    if let Some(compact) = compact(region) {
        let line = format!("{open}{prefix}{compact}{close}");
        if indent.len() + line.len() <= WIDTH {
            return line;
        }
    }
    let head = pattern.map_or(open.to_string(), |p| format!("{open}{p} =>"));
    format!("{head}\n{region}\n{indent}{close}")
}

/// The clauses on one line: their lines joined by a space, no trailing comma;
/// `None` when a comment would swallow the rest, or they are long.
fn compact(region: &str) -> Option<String> {
    if region.contains("//") || region.contains("/*") {
        return None;
    }
    let lines: Vec<&str> = region
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if lines.len() > 4 {
        return None;
    }
    let joined = lines.join(" ");
    Some(joined.strip_suffix(',').unwrap_or(&joined).to_string())
}

/// Whether a `verus_verify` argument says the item is not verified
/// (`external`, `external_body`).
pub fn is_external(arg: &str) -> bool {
    arg == "external" || arg == "external_body"
}

/// Whether an argument only shapes how a verified item is checked, and is
/// compatible with both kinds (the recursive-type modifiers).
pub fn is_modifier(arg: &str) -> bool {
    arg.starts_with("reject_recursive_types") || arg.starts_with("accept_recursive_types")
}

/// The clauses of a loop contract in the order `#[verus_spec(..)]` reads
/// them: `invariant` (once), `invariant_except_break`, `ensures`,
/// `decreases`. `verus!` also takes `invariant_except_break` first and
/// `invariant` twice, so those are merged and moved; a contract already in
/// order is returned as it is.
pub fn loop_clauses_in_order(region: &str) -> String {
    const WORDS: [&str; 4] = [
        "invariant",
        "invariant_except_break",
        "ensures",
        "decreases",
    ];
    let lines: Vec<&str> = region.lines().collect();
    let Some(first) = lines.iter().find(|l| !l.trim().is_empty()) else {
        return region.to_string();
    };
    let indent = first.len() - first.trim_start().len();
    let keyword = |line: &str| -> Option<usize> {
        if line.len() - line.trim_start().len() != indent {
            return None;
        }
        let word = line
            .trim_start()
            .split(|c: char| c.is_whitespace())
            .next()?;
        WORDS.iter().position(|w| *w == word)
    };
    let mut clauses: Vec<(usize, Vec<&str>)> = Vec::new();
    for line in &lines {
        match keyword(line) {
            Some(word) => clauses.push((word, vec![line])),
            None => match clauses.last_mut() {
                Some((_, body)) => body.push(line),
                None => return region.to_string(),
            },
        }
    }
    let ordered = clauses.windows(2).all(|pair| pair[0].0 < pair[1].0);
    if ordered {
        return region.to_string();
    }
    let mut out: Vec<String> = Vec::new();
    for (word, keyword_text) in WORDS.iter().enumerate() {
        let mut first_of_kind = true;
        for (_, body) in clauses.iter().filter(|(w, _)| *w == word) {
            let mut body: Vec<String> = body.iter().map(|l| (*l).to_string()).collect();
            if first_of_kind {
                first_of_kind = false;
            } else if let Some(head) = body.first_mut() {
                // The keyword is already written: this clause continues it.
                let rest = head.trim_start()[keyword_text.len()..]
                    .trim_start()
                    .to_string();
                if rest.is_empty() {
                    body.remove(0);
                } else {
                    *head = format!("{}{rest}", " ".repeat(indent + 4));
                }
            }
            // The previous clause's last line ends in a comma before this one.
            if let Some(last) = out.last_mut()
                && !last.trim_end().ends_with(',')
                && !last.trim_start().starts_with("//")
                && !last.trim().is_empty()
                && !WORDS.iter().any(|w| last.trim() == *w)
            {
                last.push(',');
            }
            out.extend(body);
        }
    }
    let mut text = out.join("\n");
    if region.ends_with('\n') {
        text.push('\n');
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Clauses already in order are returned as they are, a missing comma and all.
    #[test]
    fn clauses_in_order_are_left_as_they_are() {
        for region in [
            "    invariant\n        i <= n\n    decreases\n        n - i\n",
            "    invariant\n        i <= n,\n",
            "    invariant_except_break\n        i <= n\n    ensures\n        i == n\n",
        ] {
            assert_eq!(loop_clauses_in_order(region), region);
        }
    }

    /// Clauses out of order are put in order, the clause before another one ending in a
    /// comma; a second `invariant` continues the first.
    #[test]
    fn clauses_out_of_order_are_reordered_and_merged() {
        assert_eq!(
            loop_clauses_in_order("    decreases\n        n - i\n    invariant\n        i <= n\n"),
            "    invariant\n        i <= n,\n    decreases\n        n - i\n"
        );
        assert_eq!(
            loop_clauses_in_order("    invariant\n        a,\n    invariant\n        b,\n"),
            "    invariant\n        a,\n        b,\n"
        );
        assert_eq!(
            loop_clauses_in_order("    invariant a\n    invariant b\n"),
            "    invariant a,\n        b\n"
        );
        // A bare keyword gets no comma.
        assert_eq!(
            loop_clauses_in_order("    ensures\n    invariant\n        a\n"),
            "    invariant\n        a,\n    ensures\n"
        );
    }
}
