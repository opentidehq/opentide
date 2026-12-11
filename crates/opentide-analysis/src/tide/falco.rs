//! The Sysdig Secure block (`configurations.sysdig`, sysdig-1.0): what its
//! Falco condition, macro conditions, and output are checked against.
//!
//! A condition is checked with the block's own `macros` and `lists` in scope
//! (deploy expands them), against the fields of the block's `source`. A
//! tuning's condition (`append_to_rule`) is a fragment that starts with `and`
//! or `or`; a new rule's and a macro's are whole conditions.

use opentide_core::tree::{Node, Value};
use opentide_core::{Diagnostic, codes};
use opentide_falco::exceptions::{Exception, Item, Strs};
use opentide_falco::{Catalog, Context};

use crate::tide::yaml::YamlNode;

/// The Falco context of the value at `field_path` in the object `source`.
pub fn falco_context(source: &str, field_path: &[String]) -> Context {
    let object = crate::tide::yaml::parse(opentide_core::strip_bom(source));
    let block = object
        .as_ref()
        .and_then(|o| o.node().get("configurations"))
        .and_then(|c| c.get("sysdig"));
    context_for(block, field_path)
}

pub(crate) fn context_for(block: Option<Node<'_>>, field_path: &[String]) -> Context {
    let Some(block) = block else {
        return Context::default();
    };
    let text = |v: Option<Node<'_>>| v.and_then(|v| v.as_str()).map(str::to_string);
    // A Sysdig block's condition: the Sysdig agent's profile (sysdig-1.1).
    let mut ctx = Context {
        source: text(block.get("source")).filter(|s| !s.trim().is_empty()),
        sysdig: true,
        ..Context::default()
    };
    if let Some(macros) = block.get("macros").and_then(|m| m.as_sequence()) {
        for m in macros {
            if let (Some(name), Some(condition)) = (text(m.get("name")), text(m.get("condition"))) {
                ctx.macros.insert(name, condition);
            }
        }
    }
    if let Some(lists) = block.get("lists").and_then(|l| l.as_sequence()) {
        for l in lists {
            let Some(name) = text(l.get("name")) else {
                continue;
            };
            let items = l
                .get("items")
                .and_then(|i| i.as_sequence())
                .map(|items| items.iter().filter_map(|i| i.scalar_text()).collect())
                .unwrap_or_default();
            ctx.list_order.push(name.clone());
            ctx.lists.insert(name, items);
        }
    }
    let tuned = text(block.get("append_to_rule")).filter(|s| !s.trim().is_empty());
    let tuning = tuned.is_some();
    ctx.tuned_rule = tuned;
    ctx.append = match field_path {
        [_, _, last] if last == "condition" => Some(tuning),
        [.., last] if last == "output" => None,
        _ => Some(false),
    };
    ctx.macro_condition = matches!(field_path, [_, _, m, _, _] if m == "macros");
    ctx
}

/// `falco_unknown_source` on the block's `source` when it is a source Sysdig
/// runs (`opentide_core::sysdig`) that the engine has no field catalogue for:
/// its fields are then not checked. A source Sysdig does not run is the
/// model's `sysdig_source_unknown`, an error `validate` reports, so it is not
/// reported a second time here.
pub(crate) fn source_diagnostics(source: &str, block: Node<'_>) -> Vec<Diagnostic> {
    let Some(name) = block.get("source").and_then(|s| s.as_str()) else {
        return Vec::new();
    };
    // A source no custom rule may name (`observation`) is the model's
    // `sysdig_source_managed_only`, and needs no word about its fields.
    if Catalog::cached().source(name).is_some()
        || !opentide_core::sysdig::source(name).is_some_and(|s| s.custom_rules)
    {
        return Vec::new();
    }
    let path = ["configurations", "sysdig", "source"];
    vec![
        Diagnostic::warning(
            codes::FALCO_UNKNOWN_SOURCE,
            format!(
                "`{name}` is a Sysdig source the engine has no field catalogue for yet; its \
                 fields are not checked"
            ),
            crate::tide::elastic::path_range(source, &path),
        )
        .with_field_path(path.iter().map(|p| p.to_string()).collect()),
    ]
}

/// `falco_unknown_rule` on `append_to_rule` when the Falco default rules have
/// no rule by that name. Falco OSS refuses the append; on a Sysdig tenant it may
/// tune a rule Sysdig manages, so it is a warning.
pub(crate) fn tuning_diagnostics(source: &str, block: Node<'_>) -> Vec<Diagnostic> {
    let Some(name) = block.get("append_to_rule").and_then(|s| s.as_str()) else {
        return Vec::new();
    };
    if name.trim().is_empty() || Catalog::cached().rules.contains_key(name) {
        return Vec::new();
    }
    let path = ["configurations", "sysdig", "append_to_rule"];
    let field_path: Vec<String> = path.iter().map(|p| p.to_string()).collect();
    // The finding is on the value, which its fix replaces: on the key, the
    // fix wrote the rule's name over `append_to_rule` (#3125).
    let value = value_span(source, &path, name);
    let range = value.map_or_else(
        || crate::tide::elastic::path_range(source, &path),
        |(span, _, _)| opentide_core::span_to_range(source, span),
    );
    let mut d = Diagnostic::warning(
        codes::FALCO_UNKNOWN_RULE,
        format!(
            "`{name}` is not a rule of the Falco default rules: Falco refuses to append to it, and on Sysdig it must be a rule the tenant has"
        ),
        range,
    )
    .with_field_path(field_path.clone());
    if let Some(near) =
        opentide_falco::near_miss(name, Catalog::cached().rules.keys().map(String::as_str))
        && let Some((span, style, place)) = value
        && let Some(written) = crate::tide::yaml_fix(
            source,
            (style, Some(place)),
            span,
            (&near, &near),
            true,
            &mut crate::tide::ReadBack::of(place),
        )
    {
        d = d.with_suggestion(written);
    }
    vec![d]
}

/// Where the scalar at `path` holds `value` in `source`, all of it: its
/// span (inside any quotes), its style and where the scalar is. `None`
/// when the scalar is not that text.
fn value_span(
    source: &str,
    path: &[&str],
    value: &str,
) -> Option<(
    opentide_core::ByteSpan,
    crate::tide::ScalarStyle,
    crate::tide::ScalarPlace,
)> {
    let key = crate::tide::yaml_scalar::mapping_keys(source)
        .into_iter()
        .find(|k| k.path_is(path))?;
    let at = key.scalar?;
    let scalar = crate::tide::yaml_scalar::scalar_at(source, at, key.column)?;
    if scalar.text() != value || value.is_empty() {
        return None;
    }
    let first = *scalar.map().first()?;
    let after = scalar.host_end(value.len() - 1)?;
    let style = crate::tide::ScalarStyle::of(source.get(at..)?.chars().next()?);
    Some((
        opentide_core::ByteSpan::new(first, after),
        style,
        crate::tide::ScalarPlace {
            start: at,
            end: scalar.end(),
            indent: key.column,
        },
    ))
}

fn strs(v: Option<Node<'_>>) -> Option<Strs> {
    let v = v?;
    match v.value() {
        Value::Seq(items) => Some(Strs::Many(
            items.iter().filter_map(|i| i.scalar_text()).collect(),
        )),
        _ => v.scalar_text().map(Strs::One),
    }
}

fn item(v: Node<'_>) -> Item {
    match v.value() {
        Value::Seq(items) => Item::List(items.iter().map(item).collect()),
        _ => Item::Scalar(v.scalar_text().unwrap_or_default()),
    }
}

/// Falco's checks on the block's `exceptions` (opentide_falco::exceptions):
/// operators, field and value counts, and the values compiled as Falco writes
/// them into the condition.
pub(crate) fn exception_diagnostics(source: &str, block: Node<'_>) -> Vec<Diagnostic> {
    let Some(list) = block.get("exceptions").and_then(|e| e.as_sequence()) else {
        return Vec::new();
    };
    let exceptions: Vec<Exception> = list
        .iter()
        .map(|e| Exception {
            name: e
                .get("name")
                .and_then(|n| n.scalar_text())
                .unwrap_or_default(),
            fields: strs(e.get("fields")),
            comps: strs(e.get("comps")),
            values: e
                .get("values")
                .and_then(|v| v.as_sequence())
                .map(|vs| vs.iter().map(item).collect())
                .unwrap_or_default(),
        })
        .collect();
    let ctx = context_for(
        Some(block),
        &["configurations".into(), "sysdig".into(), "condition".into()],
    );
    opentide_falco::exceptions::check(&exceptions, &ctx)
        .into_iter()
        .map(|f| {
            let index = f.index.to_string();
            let path = [
                "configurations",
                "sysdig",
                "exceptions",
                index.as_str(),
                f.key,
            ];
            let range = crate::tide::elastic::path_range(source, &path);
            let d = match f.level {
                opentide_falco::compile::Level::Error => {
                    Diagnostic::error(f.code, f.message, range)
                }
                opentide_falco::compile::Level::Warning => {
                    Diagnostic::warning(f.code, f.message, range)
                }
            };
            d.with_field_path(path.iter().map(|p| p.to_string()).collect())
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::value_span;

    const PATH: [&str; 3] = ["configurations", "sysdig", "append_to_rule"];

    #[test]
    fn a_value_span_is_the_scalar_that_holds_the_text() {
        let source = "configurations:\n  sysdig:\n    append_to_rule: \"Terminal shell\"\n";
        let (span, _, place) = value_span(source, &PATH, "Terminal shell").expect("the value");
        assert_eq!(source.get(span.start..span.end), Some("Terminal shell"));
        assert_eq!(
            source.get(place.start..place.end),
            Some("\"Terminal shell\"")
        );
    }

    #[test]
    fn a_value_span_is_none_for_other_text_and_for_an_empty_value() {
        let source = "configurations:\n  sysdig:\n    append_to_rule: Terminal shell\n";
        assert!(value_span(source, &PATH, "Terminal shell").is_some());
        assert!(value_span(source, &PATH, "Other rule").is_none());
        assert!(value_span(source, &PATH, "").is_none());
        let empty = "configurations:\n  sysdig:\n    append_to_rule: \"\"\n";
        assert!(value_span(empty, &PATH, "").is_none());
    }
}
