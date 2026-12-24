//! The ways YAML writes a scalar, each put in turn into every field a HarfangLab document is
//! built from (`harfanglab_sigma_assembly.rs`, `harfanglab_yara_assembly.rs`): the value a
//! field loads as, and so what deploy sends and the editor checks, depends on how it is
//! written.

/// Each way of writing a scalar at indentation `ind`: its name and its text.
pub fn styles(ind: usize) -> Vec<(&'static str, String)> {
    let p = " ".repeat(ind + 2);
    vec![
        ("plain", "ab cd".into()),
        ("single", "'ab cd'".into()),
        ("single-doubled", "'ab''cd'".into()),
        ("double", "\"ab cd\"".into()),
        ("double-escape", "\"ab\\x20cd\\u00e9\"".into()),
        ("double-newline", "\"ab\\ncd\"".into()),
        ("double-tab", "\"ab\\tcd\"".into()),
        ("double-trail", "\"ab cd \"".into()),
        ("double-lead", "\" ab cd\"".into()),
        ("plain-multi", format!("ab\n{p}cd")),
        ("plain-multi-blank", format!("ab\n\n{p}cd")),
        ("double-multi", format!("\"ab\n{p}cd\"")),
        ("double-backslash-eol", format!("\"ab\\\n{p}cd\"")),
        ("single-multi", format!("'ab\n{p}cd'")),
        ("literal-strip", format!("|-\n{p}ab cd")),
        ("literal-clip", format!("|\n{p}ab cd")),
        ("literal-keep", format!("|+\n{p}ab cd\n")),
        ("literal-2", format!("|\n{p}ab\n{p}cd")),
        ("literal-ind", format!("|2-\n{p}  ab\n{p}cd")),
        ("literal-comment", format!("|- # c\n{p}ab cd")),
        ("folded-strip", format!(">-\n{p}ab\n{p}cd")),
        ("folded-clip", format!(">\n{p}ab\n{p}cd")),
        ("folded-more", format!(">\n{p}ab\n{p}  cd\n{p}ef")),
        ("tag", "!!str ab cd".into()),
        ("anchor", "&x ab cd".into()),
        ("anchor-literal", format!("&x |-\n{p}ab cd")),
        ("next-line", format!("\n{p}ab cd")),
        ("next-line-double", format!("\n{p}\"ab cd\"")),
        ("comment", "ab cd # c".into()),
        ("tab-comment", "ab cd\t# c".into()),
        ("tab-trail", "ab cd\t".into()),
        ("empty", String::new()),
        ("null", "~".into()),
        ("empty-q", "''".into()),
        ("number", "007".into()),
        ("float", "1.50".into()),
        ("hex", "0x10".into()),
        ("bool", "true".into()),
        ("bool11", "yes".into()),
        ("date", "2026-01-01".into()),
        ("nbsp", "\"ab\u{a0}cd\"".into()),
        ("nel", "ab\u{85}cd".into()),
        ("ls", "ab\u{2028}cd".into()),
        ("emoji", "ab \u{1f600}".into()),
        ("quote", "ab \"q\" cd".into()),
        ("backslash", "ab\\cd".into()),
    ]
}

/// `template` with `@field@` written as `style` in each way [`styles`] has, the style's
/// continuation lines indented past the field's line: a name and the rule for each.
pub fn written(template: &str, field: &str, defaults: &[(&str, &str)]) -> Vec<(String, String)> {
    let mark = format!("@{field}@");
    let indent = template
        .lines()
        .find(|line| line.contains(&mark))
        .map_or(0, |line| line.len() - line.trim_start().len());
    styles(indent)
        .into_iter()
        .map(|(name, style)| {
            let mut rule = template.replace(&mark, &style);
            for (key, value) in defaults {
                rule = rule.replace(&format!("@{key}@"), value);
            }
            (format!("{field} {name}"), rule)
        })
        .collect()
}
