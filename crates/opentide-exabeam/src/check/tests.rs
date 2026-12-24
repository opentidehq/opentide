use super::*;
use crate::lexer::{
    bare_end, first_char, hyphen_word_end, starts_with_in, statement_alias,
    strip_prefix_ignore_case, trailing_limit,
};

/// Hinnant's `days_from_civil` as the code read before its proof
/// (#2646): the cross-check of the restructured kernel.
fn reference_days(y: i128, m: i128, d: i128) -> i128 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (m + if m > 2 { -3 } else { 9 }) + 2).div_euclid(5) + d - 1;
    let doe = yoe * 365 + yoe.div_euclid(4) - yoe.div_euclid(100) + doy;
    era * 146_097 + doe - 719_468
}

#[test]
fn days_from_civil_is_the_reference_count() {
    for y in [
        0, 1, 3, 4, 99, 100, 101, 399, 400, 401, 1600, 1900, 1969, 1970, 2000, 2024, 2100, 9999,
    ] {
        for m in 0..100 {
            for d in [0, 1, 15, 28, 29, 30, 31, 99] {
                assert_eq!(
                    i128::from(days_from_civil(y, m, d)),
                    reference_days(y.into(), m.into(), d.into()),
                    "{y}-{m}-{d}"
                );
            }
        }
    }
}

#[test]
fn datetimes_and_epochs() {
    assert_eq!(datetime_ms("2000-03-01T00:00:00Z"), Some(951_868_800_000));
    assert_eq!(
        datetime_ms("0000-01-01T00:00:00Z"),
        Some(-62_167_219_200_000)
    );
    // The shape alone, as the reference checker reads it (#2603).
    assert_eq!(
        datetime_ms("2024-13-01T00:00:00Z"),
        datetime_ms("2025-01-01T00:00:00Z")
    );
    assert_eq!(datetime_ms("1970-01-01T01:00:00+01:00"), Some(0));
    assert_eq!(datetime_ms("1970-01-01T00:00:00.12-00:30"), Some(1_800_120));
    assert_eq!(datetime_ms("1970-01-01T00:00:00.1234Z"), None);
    assert_eq!(epoch_ms("0000000000"), Some(0));
    assert_eq!(epoch_ms("1700000000000"), Some(1_700_000_000_000));
    assert_eq!(epoch_ms(&"9".repeat(60)), Some(EPOCH_MS_CAP));
    assert_eq!(epoch_ms(&format!("{}1", "0".repeat(60))), Some(1));
    assert_eq!(epoch_ms("123456789"), None);
    assert_eq!(epoch_ms("12345678901x"), None);
}

#[test]
fn numbers_and_datetimes() {
    assert!(is_number("12"));
    assert!(is_number("-1.5"));
    assert!(!is_number("1."));
    assert!(!is_number("1e3"));
    assert!(is_datetime("2026-11-01T00:00:00Z"));
    assert!(is_datetime("2026-11-01T00:00:00.123+01:00"));
    assert!(!is_datetime("2026-11-01"));
}

/// `re2_rewrite` before its kernel was proved (#2647), kept to check the
/// kernel against.
#[expect(clippy::too_many_lines, reason = "the old code, kept whole")]
fn re2_rewrite_as_before(pattern: &str) -> Result<String, Re2Refusal> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::with_capacity(pattern.len() + 8);
    let mut i = 0;
    let mut class_depth = 0usize;
    // The last item was a repetition operator (`*`, `+`, `?`, `{n,m}`).
    let mut repeated = false;
    let mut depth = 0u32;
    let mut names: Vec<String> = Vec::new();
    let escape = |c: char, out: &mut String| out.push_str(&format!("\\x{{{:X}}}", c as u32));
    while i < chars.len() {
        let c = chars[i];
        if c == '\\' {
            let Some(&next) = chars.get(i + 1) else {
                return Err(Re2Refusal::TrailingBackslash);
            };
            if next == 'Q' && class_depth > 0 {
                return Err(Re2Refusal::QuoteInClass);
            }
            if next.is_ascii_digit() {
                // RE2: `\0`, and `\1`-`\7` before another octal digit, are octal
                // (up to three digits); any other digit is a back-reference.
                let octal = |j: usize| chars.get(j).is_some_and(|c| ('0'..='7').contains(c));
                if next == '0' || (next <= '7' && octal(i + 2)) {
                    let mut j = i + 2;
                    while j < i + 4 && octal(j) {
                        j += 1;
                    }
                    let digits: String = chars[i + 1..j].iter().collect();
                    let code = u32::from_str_radix(&digits, 8).unwrap_or(0);
                    out.push_str(&format!("\\x{{{code:X}}}"));
                    i = j;
                    repeated = false;
                    continue;
                }
                return Err(Re2Refusal::BackReference);
            }
            if next == 'Q' {
                // `\Q…\E` (or to the end): every character is literal.
                let mut j = i + 2;
                while j < chars.len() && !(chars[j] == '\\' && chars.get(j + 1) == Some(&'E')) {
                    escape(chars[j], &mut out);
                    j += 1;
                }
                i = (j + 2).min(chars.len());
                repeated = false;
                continue;
            }
            if matches!(next, 'p' | 'P' | 'x') && chars.get(i + 2) == Some(&'{') {
                // `\p{Greek}`, `\x{263a}`: the braces belong to the escape.
                let Some(close) = (i + 3..chars.len()).find(|&j| chars[j] == '}') else {
                    return Err(Re2Refusal::MissingBrace);
                };
                out.extend(&chars[i..=close]);
                i = close + 1;
                repeated = false;
                continue;
            }
            if next.is_ascii() && !next.is_ascii_alphanumeric() && next != '_' {
                escape(next, &mut out);
            } else {
                out.push(c);
                out.push(next);
            }
            i += 2;
            repeated = false;
            continue;
        }
        if class_depth > 0 {
            match c {
                '[' if chars.get(i + 1) == Some(&':') => {
                    // A POSIX class `[:alpha:]` inside a class.
                    if let Some(end) = (i + 2..chars.len().saturating_sub(1))
                        .find(|&j| chars[j] == ':' && chars[j + 1] == ']')
                    {
                        let name: String = chars[i + 2..end].iter().collect();
                        let name = name.strip_prefix('^').unwrap_or(&name);
                        if !POSIX_CLASSES.contains(&name) {
                            return Err(Re2Refusal::PosixClass(name.to_owned()));
                        }
                        out.extend(&chars[i..end + 2]);
                        i = end + 2;
                        continue;
                    }
                    out.push_str("\\[");
                }
                // A literal in RE2; nesting or a set operation (`&&`, `~~`)
                // for the `regex` crate.
                '[' | '&' | '~' => escape(c, &mut out),
                ']' => {
                    class_depth -= 1;
                    out.push(c);
                }
                _ => out.push(c),
            }
            i += 1;
            continue;
        }
        match c {
            '[' => {
                class_depth = 1;
                out.push(c);
                i += 1;
                // `[]` and `[^]` start with a literal `]`.
                if chars.get(i) == Some(&'^') {
                    out.push('^');
                    i += 1;
                }
                if chars.get(i) == Some(&']') {
                    out.push_str("\\]");
                    i += 1;
                }
                repeated = false;
                continue;
            }
            '*' | '+' | '?' => {
                if repeated {
                    if c == '+' {
                        return Err(Re2Refusal::PossessiveQuantifier);
                    }
                    return Err(Re2Refusal::BadRepetition(c));
                }
                out.push(c);
                i += 1;
                if chars.get(i) == Some(&'?') {
                    out.push('?');
                    i += 1;
                }
                repeated = true;
                continue;
            }
            '{' => {
                if let Some((end, low, high)) = repetition_at_as_before(&chars, i) {
                    if repeated {
                        return Err(Re2Refusal::BadRepetition('{'));
                    }
                    if low > RE2_MAX_REPEAT || high.is_some_and(|h| h > RE2_MAX_REPEAT) {
                        return Err(Re2Refusal::RepetitionTooLarge);
                    }
                    out.extend(&chars[i..end]);
                    i = end;
                    if chars.get(i) == Some(&'?') {
                        out.push('?');
                        i += 1;
                    }
                    repeated = true;
                    continue;
                }
                out.push_str("\\{");
            }
            // Literals in RE2 outside a class.
            ']' | '}' => escape(c, &mut out),
            '(' if chars.get(i + 1) == Some(&'?') => {
                let after: String = chars[i + 2..chars.len().min(i + 4)].iter().collect();
                if after.starts_with(['=', '!']) || after == "<=" || after == "<!" {
                    return Err(Re2Refusal::LookAround);
                }
                if after.starts_with('>') {
                    return Err(Re2Refusal::AtomicGroup);
                }
                if after.starts_with('<') || after == "P<" {
                    // A named group: RE2 takes `[A-Za-z0-9_]+`, once each; the
                    // `regex` crate wants a letter or `_` first, so it gets `n_`.
                    let start = i + if after.starts_with('<') { 3 } else { 4 };
                    let close = (start..chars.len()).find(|&j| chars[j] == '>');
                    let name: String =
                        close.map_or(String::new(), |c| chars[start..c].iter().collect());
                    if name.is_empty()
                        || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    {
                        return Err(Re2Refusal::GroupName(name));
                    }
                    if names.contains(&name) {
                        return Err(Re2Refusal::DuplicateGroupName(name));
                    }
                    out.push_str(&format!("(?P<n_{name}>"));
                    names.push(name);
                    depth += 1;
                    if depth > RE2_MAX_DEPTH {
                        return Err(Re2Refusal::TooDeep);
                    }
                    i = close.map_or(chars.len(), |c| c + 1);
                    repeated = false;
                    continue;
                }
                // Flags: `(?i)`, `(?i-s:`; names and groups pass through.
                let mut j = i + 2;
                while j < chars.len() && (chars[j].is_ascii_alphabetic() || chars[j] == '-') {
                    j += 1;
                }
                if j > i + 2
                    && matches!(chars.get(j), Some(':' | ')'))
                    && chars[i + 2] != 'P'
                    && let Some(bad) = chars[i + 2..j]
                        .iter()
                        .find(|f| !matches!(f, 'i' | 'm' | 's' | 'U' | '-'))
                {
                    return Err(Re2Refusal::Flag(*bad));
                }
                if chars.get(j) == Some(&')') {
                    // `(?i)`: flags from here on, not a group.
                    out.extend(&chars[i..=j]);
                    i = j + 1;
                    repeated = false;
                    continue;
                }
                depth += 1;
                if depth > RE2_MAX_DEPTH {
                    return Err(Re2Refusal::TooDeep);
                }
                out.push(c);
            }
            '(' => {
                depth += 1;
                if depth > RE2_MAX_DEPTH {
                    return Err(Re2Refusal::TooDeep);
                }
                out.push(c);
            }
            ')' => {
                depth = depth.saturating_sub(1);
                out.push(c);
            }
            _ => out.push(c),
        }
        repeated = false;
        i += 1;
    }
    Ok(out)
}

/// `repetition_at` before its kernel was proved (#2647).
fn repetition_at_as_before(chars: &[char], at: usize) -> Option<(usize, u32, Option<u32>)> {
    let mut i = at + 1;
    let digits = |i: &mut usize| -> Option<u32> {
        let start = *i;
        while *i < chars.len() && chars[*i].is_ascii_digit() {
            *i += 1;
        }
        (*i > start).then(|| {
            chars[start..*i]
                .iter()
                .collect::<String>()
                .parse()
                .unwrap_or(u32::MAX)
        })
    };
    let low = digits(&mut i)?;
    let high = match chars.get(i)? {
        '}' => Some(low),
        ',' => {
            i += 1;
            if chars.get(i) == Some(&'}') {
                None
            } else {
                Some(digits(&mut i)?)
            }
        }
        _ => return None,
    };
    if chars.get(i) != Some(&'}') {
        return None;
    }
    Some((i + 1, low, high))
}

#[test]
fn the_re2_kernel_rewrites_as_before() {
    let alphabet = [
        "\\",
        "[",
        "]",
        "(",
        ")",
        "?",
        "*",
        "+",
        "{",
        "}",
        ",",
        "0",
        "1",
        "7",
        "8",
        "9",
        "12",
        "1001",
        "99999999999",
        ":",
        "^",
        "<",
        ">",
        "P",
        "Q",
        "E",
        "x",
        "p",
        "=",
        "!",
        "a",
        "i",
        "U",
        "z",
        "-",
        "_",
        "&",
        "~",
        "'",
        " ",
        "\u{e9}",
        "\u{1F600}",
        "[:alpha:]",
        "[:foo:]",
        "(?P<",
        "(?<",
        "\\Q",
        "\\E",
        "\\x{",
        "\\p{",
    ];
    let mut seed: u32 = 11;
    let mut next = || {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize
    };
    let samples = [
        "",
        "a{2}{3}",
        "(?P<x>a)(?<x>b)",
        "[[:^alpha:]]",
        "[]a]",
        "[^]a]",
        r"\Qa.b\E+",
        r"\0\17\777\8",
        "(?i-s:a)",
        "(?x)a",
        "a{1,1001}",
        "\\",
        r"\p{Greek",
        "(?<=a)",
    ];
    for pattern in samples {
        assert_eq!(
            re2_rewrite(pattern),
            re2_rewrite_as_before(pattern),
            "{pattern:?}"
        );
    }
    for _ in 0..20_000 {
        let n = next() % 12;
        let pattern: std::string::String =
            (0..n).map(|_| alphabet[next() % alphabet.len()]).collect();
        assert_eq!(
            re2_rewrite(&pattern),
            re2_rewrite_as_before(&pattern),
            "{pattern:?}"
        );
    }
    let deep = "(".repeat(1001);
    assert_eq!(re2_rewrite(&deep), re2_rewrite_as_before(&deep));
}

#[test]
fn a_re2_refusal_names_its_variant_and_keeps_its_words() {
    let cases: [(&str, Re2Refusal, &str); 14] = [
        (
            "a\\",
            Re2Refusal::TrailingBackslash,
            "trailing backslash at end of expression",
        ),
        (
            "[\\Q]",
            Re2Refusal::QuoteInClass,
            "\\Q is not an escape inside a class",
        ),
        (
            r"(a)\1",
            Re2Refusal::BackReference,
            "back-references are not RE2",
        ),
        (
            r"\p{Greek",
            Re2Refusal::MissingBrace,
            "missing } in an escape",
        ),
        (
            "[[:nope:]]",
            Re2Refusal::PosixClass("nope".into()),
            "[:nope:] is not an RE2 character class",
        ),
        (
            "a++",
            Re2Refusal::PossessiveQuantifier,
            "possessive quantifiers are not RE2",
        ),
        (
            ".**",
            Re2Refusal::BadRepetition('*'),
            "bad repetition operator: *",
        ),
        (
            "a{2}{3}",
            Re2Refusal::BadRepetition('{'),
            "bad repetition operator: {",
        ),
        (
            "a{1001}",
            Re2Refusal::RepetitionTooLarge,
            "bad repetition operator: counts are at most 1000",
        ),
        (
            "foo(?=bar)",
            Re2Refusal::LookAround,
            "look-around is not RE2",
        ),
        (
            "(?>a)",
            Re2Refusal::AtomicGroup,
            "atomic groups are not RE2",
        ),
        (
            "(?P<a-b>x)",
            Re2Refusal::GroupName("a-b".into()),
            "invalid capture group name `a-b`",
        ),
        (
            "(?P<n>a)(?P<n>b)",
            Re2Refusal::DuplicateGroupName("n".into()),
            "duplicate capture group name `n`",
        ),
        (
            "(?x)a b",
            Re2Refusal::Flag('x'),
            "invalid named capture or flag: x",
        ),
    ];
    for (pattern, variant, words) in cases {
        let refusal = re2_rewrite(pattern).unwrap_err();
        assert_eq!(refusal, variant, "{pattern}");
        assert_eq!(refusal.to_string(), words, "{pattern}");
        assert_eq!(re2_refusal(pattern).as_deref(), Some(words), "{pattern}");
    }
    let deep = "(".repeat(1001);
    assert_eq!(re2_rewrite(&deep).unwrap_err(), Re2Refusal::TooDeep);
    assert_eq!(Re2Refusal::TooDeep.to_string(), "nesting deeper than 1000");
}

/// RE2's properties are `Any`, its categories and its scripts, by name: `regex-syntax` takes
/// more (`Letter`, `sc=Greek`, `greek`) and refuses `\p{^X}`, which RE2 takes as `\P{X}`
/// (#4148). Checked against google-re2.
#[test]
fn a_property_is_one_re2_has() {
    for ok in [
        r"\p{L}",
        r"\pL",
        r"\pN",
        r"\p{Greek}",
        r"\P{Greek}",
        r"\p{^Greek}",
        r"\P{^Greek}",
        r"[\p{^Greek}]",
        r"\p{Any}",
        r"\p{Latin}",
        r"\p{Lu}",
        r"\\p{Letter}",
        r"\Q\p{Letter}\E",
        r"\Q\p{^Greek}\E",
        r"\\p{^Greek}",
        r"\Q\\\p{Letter}\E",
        r"\Q\p{Letter}",
        r"\Q\\E\p{Greek}",
    ] {
        assert_eq!(re2_refusal(ok), None, "{ok}");
    }
    for (bad, name) in [
        (r"\p{Letter}", r"\p{Letter}"),
        (r"\P{Letter}", r"\P{Letter}"),
        (r"\p{Alphabetic}", r"\p{Alphabetic}"),
        (r"\p{sc=Greek}", r"\p{sc=Greek}"),
        (r"\p{IsGreek}", r"\p{IsGreek}"),
        (r"\p{greek}", r"\p{greek}"),
        (r"[\p{Letter}]", r"\p{Letter}"),
        (r"a\p{Letter}b", r"\p{Letter}"),
        // `\\` inside `\Q..\E` is not a quoted backslash: `\E` ends the run.
        (r"\Q\\E\p{Letter}", r"\p{Letter}"),
    ] {
        assert_eq!(
            re2_refusal(bad).as_deref(),
            Some(format!("{name} is not an RE2 character property").as_str()),
            "{bad}"
        );
    }
    // No brace: the name is the one character after `\p`, whatever it is. RE2 refuses each;
    // `regex-syntax` refuses them first, in its own words.
    for bad in [r"\p^", r"\p^L", r"\pé", r"\p{é}", r"[\p^]"] {
        assert_eq!(
            re2_refusal(bad).as_deref(),
            Some("Unicode property not found"),
            "{bad}"
        );
    }
    assert_eq!(
        Re2Refusal::Property(r"\p{Letter}".into()).to_string(),
        r"\p{Letter} is not an RE2 character property"
    );
    // What a user sees: one `exabeam_regex` on the pattern (the string's `\\` is one backslash).
    let text = r#"process_command_line: RGX("\\p{Letter}")"#;
    let findings = check(text, Profile::Rule).findings;
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].code, codes::EXABEAM_REGEX);
    assert_eq!(
        findings[0].message,
        r"invalid RE2 pattern: \p{Letter} is not an RE2 character property"
    );
    let clean = r#"process_command_line: RGX("\\p{^Greek}")"#;
    let findings = check(clean, Profile::Rule).findings;
    assert!(
        findings.iter().all(|f| f.code != codes::EXABEAM_REGEX),
        "{findings:?}"
    );
}

/// RE2's script names are its own list, exact and case-sensitive: the ISO 15924 aliases,
/// the names `regex-syntax` normalises and the scripts of a newer Unicode are refused,
/// negated or not. Checked against google-re2.
#[test]
fn only_re2s_script_names_are_taken() {
    for name in [
        "Latin",
        "Old_Italic",
        "Tai_Tham",
        "Nko",
        "SignWriting",
        "Nag_Mundari",
    ] {
        assert_eq!(re2_refusal(&format!(r"\p{{{name}}}")), None, "{name}");
    }
    for name in [
        "Latn",
        "Hani",
        "Zyyy",
        "Olditalic",
        "Taitham",
        "N_Ko",
        "Qaac",
        "latin",
        "Garay",
        "Todhri",
        "Signwriting",
    ] {
        let escape = format!(r"\p{{{name}}}");
        let message = format!("{escape} is not an RE2 character property");
        assert_eq!(re2_refusal(&escape), Some(message), "{name}");
    }
    // Names `regex-syntax` refuses too, so they are refused in its words.
    for (name, why) in [
        ("Unknown", "Unicode property value not found"),
        ("Katakana_Or_Hiragana", "Unicode property value not found"),
    ] {
        assert_eq!(
            re2_refusal(&format!(r"\p{{{name}}}")).as_deref(),
            Some(why),
            "{name}"
        );
    }
    for (bad, escape) in [
        (r"\p{^Latn}", r"\p{^Latn}"),
        (r"\P{^Adlm}", r"\P{^Adlm}"),
        (r"[^\p{^Olditalic}]", r"\p{^Olditalic}"),
    ] {
        assert_eq!(
            re2_refusal(bad),
            Some(format!("{escape} is not an RE2 character property")),
            "{bad}"
        );
    }
    for ok in [r"\p{^Greek}", r"\P{^Adlam}"] {
        assert_eq!(re2_refusal(ok), None, "{ok}");
    }
    let text = r#"process_command_line: RGX("\\p{Latn}")"#;
    let findings = check(text, Profile::Rule).findings;
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].code, codes::EXABEAM_REGEX);
    assert_eq!(
        findings[0].message,
        r"invalid RE2 pattern: \p{Latn} is not an RE2 character property"
    );
}

/// A `\E` that closes no `\Q` is an error in RE2 (`invalid escape sequence: \E`), whatever
/// follows it, so `\E\p{Letter}` and `\E\p{Greek}` are both refused.
#[test]
fn a_lone_end_of_quote_is_refused_before_the_property() {
    for pattern in [r"\E\p{Letter}", r"\E\p{Greek}"] {
        assert_eq!(
            re2_refusal(pattern).as_deref(),
            Some("unrecognized escape sequence"),
            "{pattern}"
        );
    }
}

/// RE2 refuses a POSIX class name it lacks whatever its letters, upper case and digits
/// included (#4285). Checked against google-re2.
#[test]
fn every_posix_class_name_re2_lacks_is_refused() {
    for (pattern, name) in [
        ("[[:FOO:]]", "FOO"),
        ("[[:Alpha:]]", "Alpha"),
        ("[[:a1:]]", "a1"),
        ("[[:^Foo:]]", "Foo"),
    ] {
        assert_eq!(
            re2_rewrite(pattern),
            Err(Re2Refusal::PosixClass(name.into())),
            "{pattern}"
        );
        // `re2_rewrite_as_before` refuses them too: it changed with this fix.
        assert_eq!(re2_rewrite(pattern), re2_rewrite_as_before(pattern));
    }
    let text = r#"process_command_line: RGX("x[[:Alpha:]]y")"#;
    let findings = check(text, Profile::Rule).findings;
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].code, codes::EXABEAM_REGEX);
    assert_eq!(
        findings[0].message,
        "invalid RE2 pattern: [:Alpha:] is not an RE2 character class"
    );
    let findings = check(r#"process_command_line: RGX("[[:alpha:]]")"#, Profile::Rule).findings;
    assert!(
        findings.iter().all(|f| f.code != codes::EXABEAM_REGEX),
        "{findings:?}"
    );
}

/// RE2 multiplies nested counts and refuses a product over 1000, as it refuses a lone
/// count over 1000 (#4148): `(a{500}){3}` is 1500. Checked against google-re2.
#[test]
fn nested_counts_past_1000_are_refused() {
    for bad in [
        "(a{500}){3}",
        "(a{2}){501}",
        "(a{500,}){3}",
        "((a{10}){10}){11}",
        "x(a{500}){3}?y",
    ] {
        assert!(
            matches!(re2_rewrite(bad), Err(Re2Refusal::NestedRepetition(_))),
            "{bad}: {:?}",
            re2_rewrite(bad)
        );
    }
    assert_eq!(
        re2_refusal("(a{500}){3}").as_deref(),
        Some("invalid repetition size: {3} multiplies nested counts past 1000")
    );
    assert_eq!(
        re2_rewrite("x(a{500}){3}?y"),
        Err(Re2Refusal::NestedRepetition("{3}?".into()))
    );
    for ok in [
        "(a{10}){3}",
        "a{1000}",
        "(a{2}){500}",
        "(a{500}){2,}",
        "(a{1000}){0}",
        "((a{10}){10}){10}",
        "(a{500})(b{3})",
        "[(a{500}){3}]",
    ] {
        assert!(re2_refusal(ok).is_none(), "{ok}: {:?}", re2_refusal(ok));
    }
    // A lone count keeps its refusal; a descending range is `regex-syntax`'s.
    assert_eq!(re2_rewrite("a{1001}"), Err(Re2Refusal::RepetitionTooLarge));
    assert!(re2_rewrite("a{3,2}").is_ok());
    assert!(re2_refusal("a{3,2}").is_some());
    // What a user sees: one `exabeam_regex` on the pattern.
    let text = r#"process_command_line: RGX("(a{500}){3}")"#;
    let findings = check(text, Profile::Rule).findings;
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].code, codes::EXABEAM_REGEX);
    assert_eq!(
        findings[0].message,
        "invalid RE2 pattern: invalid repetition size: {3} multiplies nested counts past 1000"
    );
    for clean in [
        r#"process_command_line: RGX("(a{10}){3}")"#,
        r#"process_command_line: RGX("a{1000}")"#,
    ] {
        let findings = check(clean, Profile::Rule).findings;
        assert!(
            findings.iter().all(|f| f.code != codes::EXABEAM_REGEX),
            "{clean}: {findings:?}"
        );
    }
}

#[test]
fn re2_refusals() {
    assert!(re2_refusal("^a+b$").is_none());
    assert!(re2_refusal("(?i)admin").is_none());
    assert!(re2_refusal(r"(a)\1").is_some());
    assert!(re2_refusal(r"\\1").is_none());
    assert!(re2_refusal("foo(?=bar)").is_some());
    assert!(re2_refusal("(?>a)").is_some());
    assert!(re2_refusal("a++").is_some());
    assert!(re2_refusal("[a-").is_some());
    // RE2 reads these as literals or escapes; the `regex` crate would not.
    assert!(re2_refusal("a{2,").is_none());
    assert!(re2_refusal("${?input}?").is_none());
    assert!(re2_refusal(r"({\d}){2,}").is_none());
    assert!(re2_refusal(r".*\ .*").is_none());
    assert!(re2_refusal(r"[a[b]").is_none());
    assert!(re2_refusal(r"[&&]").is_none());
    assert!(re2_refusal(r"\Q.*\E+").is_none());
    assert!(re2_refusal("a]").is_none());
    // ... and refuses what the `regex` crate takes.
    assert!(re2_refusal(".**").is_some());
    assert!(re2_refusal("a{2}{3}").is_some());
    assert!(re2_refusal("a{1001}").is_some());
    assert!(re2_refusal("(?x)a b").is_some());
    assert!(re2_refusal("a*?").is_none());
    assert!(re2_refusal("(?i)a").is_none());
    assert!(re2_refusal("(?P<n>a)").is_none());
    assert!(re2_refusal("[[:alpha:]]").is_none());
    // The spec review's cases (exabeam-1.0, `exabeam_regex`).
    for ok in [
        r"\pL+",
        r"\p{Greek}",
        r"end\z",
        r"\x{263a}",
        "(?<n>a)",
        "[a?+]",
        "[*+]",
        "[(?=]",
        "a(?i)b",
        "(?U)a+",
        "a$?",
        "^*a",
        r"\b+",
        r"\0",
        r"\012",
        r"\12",
        r"[\01]",
        "[[:^alpha:]]",
        "(?P<1a>x)",
        "(?i:(a))",
    ] {
        assert!(re2_refusal(ok).is_none(), "{ok}: {:?}", re2_refusal(ok));
    }
    for bad in [
        r"end\Z",
        "a{2,1001}",
        "a*+",
        "a{2}+",
        "(?P=n)",
        "(?#note)a",
        "a\\\u{a0}b",
        r"\1",
        r"\18",
        r"\8",
        r"[\1]",
        "[[:foo:]]",
        "(?P<a.b>x)",
        "(?<n>a)(?<n>b)",
        r"[\Q]\E]",
    ] {
        assert!(re2_refusal(bad).is_some(), "{bad}");
    }
}

#[test]
fn ip_addresses() {
    assert!(parse_ip("10.0.0.1").is_some());
    assert!(parse_ip("fe80::1%eth0").is_some());
    assert!(parse_ip("010.0.0.1").is_none());
    // A scope is not empty, and is one.
    assert!(parse_ip("fe80::1%").is_none());
    assert!(parse_ip("fe80::1%a%b").is_none());
    assert_eq!(cidr_version("10.0.0.0/8"), Some(4));
    assert_eq!(cidr_version("10.0.0.0/33"), None);
    assert_eq!(cidr_version("fd00::/8"), Some(6));
}
/// #1946: the checker's text helpers among multi-byte text.
#[test]
fn helpers_read_multi_byte_text() {
    assert_eq!(strip_prefix_ignore_case("LiMité", "limit"), Some("é"));
    assert_eq!(strip_prefix_ignore_case("é", "in"), None);
    assert_eq!(strip_prefix_ignore_case("😀", "limit"), None);
    assert_eq!(first_char("😀é"), "😀");
    assert_eq!(first_char(""), "");
    assert!(starts_with_in("IN (é)"));
    assert!(!starts_with_in("iné"));
    assert!(trailing_limit("limit 10 "));
    assert!(!trailing_limit("limit é"));
    assert!(!trailing_limit("limité 1"));
    assert!(statement_alias("AS t"));
    assert!(!statement_alias("as té"));
    assert!(statement_alias("as t LIMIT 5"));
    assert!(!statement_alias("as t limité"));
    assert!(!statement_alias("asé t"));
    assert_eq!(
        hyphen_word_end("é group-by x", "é ".len()),
        Some("é group-by".len())
    );
    assert_eq!(hyphen_word_end("order-byé", 0), None);
    assert_eq!(bare_end("é😀 x", 0), Some("é😀".len()));
    assert_eq!(
        cidr_at("é[ 10.0.0.0/8 ]", "é[".len()),
        Some(("é[ ".len(), "é[ 10.0.0.0/8".len()))
    );
    assert_eq!(datetime_ms("1970-01-01T00:00:01.5Z"), Some(1500));
}
