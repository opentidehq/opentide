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

use std::cell::RefCell;
use std::sync::Arc;

use opentide_core::sysdig::{FalcoWorkspace, TenantNames, Tenants};

thread_local! {
    /// The workspace's snapshotted Sysdig tenants for the analysis running
    /// on this thread ([`with_sysdig_tenants`]).
    static SYSDIG_TENANTS: RefCell<Option<Arc<Tenants>>> = const { RefCell::new(None) };
    /// The workspace's `[[macros]]` and `[[lists]]` of `sysdig.toml` for the analysis running on
    /// this thread ([`with_falco_definitions`]).
    static FALCO_DEFINITIONS: RefCell<Option<Arc<FalcoWorkspace>>> = const { RefCell::new(None) };
}

/// Runs `f` with `tenants` as the workspace's snapshotted Sysdig tenants
/// (sysdig-1.1 1.7, #3493): a Sysdig block's condition, macros and
/// `append_to_rule` then resolve against the snapshots of the tenants the
/// rule deploys to. `None` keeps what an enclosing call set (a host with
/// no snapshots of its own inside one that read them); outside every call,
/// no snapshot, as before.
///
/// The scope is the calling thread's, as `opentide_ecs::with_declared_fields`'s
/// is: each entry point of this crate sets it from its host
/// ([`crate::WorkspaceHost::sysdig_tenants`]) around the work it does, on
/// the thread that does it. So the language server sets it per request,
/// from the request's root, on whichever of its threads analyses the
/// document (its `SessionHost`), and `lint`'s rayon jobs set it per file,
/// from `queries::Profiles`. Nothing set on one thread is seen on another,
/// and nothing outlives the call that set it.
pub fn with_sysdig_tenants<R>(tenants: Option<Arc<Tenants>>, f: impl FnOnce() -> R) -> R {
    let Some(tenants) = tenants else {
        return f();
    };
    let tenants = Some(tenants);
    struct Restore(Option<Arc<Tenants>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            SYSDIG_TENANTS.with(|cell| *cell.borrow_mut() = previous);
        }
    }
    let previous = SYSDIG_TENANTS.with(|cell| cell.replace(tenants));
    let _restore = Restore(previous);
    f()
}

/// Runs `f` with `workspace` as the workspace's `[[macros]]` and `[[lists]]` of `sysdig.toml` and
/// configured Sysdig tenants (sysdig-1.1 1.13; #3493): a Sysdig
/// block's bare names resolve against the definitions that deploy to the
/// tenants it reaches (its `tenants`, else the configured ones) after the
/// block, before the snapshot. As
/// [`with_sysdig_tenants`]: `None` keeps an enclosing scope, the scope is
/// the calling thread's, and nothing outlives the call.
pub fn with_falco_definitions<R>(
    workspace: Option<Arc<FalcoWorkspace>>,
    f: impl FnOnce() -> R,
) -> R {
    let Some(workspace) = workspace else {
        return f();
    };
    struct Restore(Option<Arc<FalcoWorkspace>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            FALCO_DEFINITIONS.with(|cell| *cell.borrow_mut() = previous);
        }
    }
    let previous = FALCO_DEFINITIONS.with(|cell| cell.replace(Some(workspace)));
    let _restore = Restore(previous);
    f()
}

/// The workspace's definitions and configured tenants in scope
/// ([`with_falco_definitions`]); `None` outside one, which costs nothing.
fn scoped_workspace() -> Option<Arc<FalcoWorkspace>> {
    FALCO_DEFINITIONS.with(|cell| cell.borrow().clone())
}

/// The tenants the block's `tenants` key names, when it names any.
fn named_tenants(block: Node<'_>) -> Option<Vec<String>> {
    block
        .get("tenants")
        .and_then(|t| t.as_sequence())
        .map(|tenants| {
            tenants
                .iter()
                .filter_map(|t| t.as_str().map(str::to_owned))
                .collect()
        })
}

/// The snapshotted tenants a block deploys to: those its `tenants` names,
/// else every one with a snapshot.
pub(crate) fn block_tenants(block: Node<'_>) -> Vec<(String, Arc<TenantNames>)> {
    SYSDIG_TENANTS.with(|cell| {
        let Some(all) = cell.borrow().clone() else {
            return Vec::new();
        };
        let named: Option<Vec<String>> =
            block
                .get("tenants")
                .and_then(|t| t.as_sequence())
                .map(|tenants| {
                    tenants
                        .iter()
                        .filter_map(|t| t.as_str().map(str::to_owned))
                        .collect()
                });
        // A rule that names no tenants reaches the tenants the workspace
        // configures: the snapshot of another is no tenant of the rule.
        let configured = scoped_workspace()
            .map(|w| w.tenants.clone())
            .unwrap_or_default();
        all.iter()
            .filter(|(tenant, _)| match &named {
                Some(named) => named.contains(*tenant),
                None => configured.is_empty() || configured.contains(*tenant),
            })
            .map(|(tenant, names)| (tenant.clone(), Arc::clone(names)))
            .collect()
    })
}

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
    let workspace = scoped_workspace();
    let mut ctx = Context {
        source: text(block.get("source")).filter(|s| !s.trim().is_empty()),
        sysdig: true,
        tenants: block_tenants(block),
        definitions: workspace.as_ref().map(|w| Arc::clone(&w.definitions)),
        block_tenants: workspace.as_ref().and_then(|_| named_tenants(block)),
        configured_tenants: workspace
            .as_ref()
            .map(|w| w.tenants.clone())
            .unwrap_or_default(),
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

/// `falco_unknown_rule` on `append_to_rule` when the Falco default rules have
/// no rule by that name. Falco OSS refuses the append; on a Sysdig tenant it may
/// tune a rule Sysdig manages, so it is a warning.
pub(crate) fn tuning_diagnostics(source: &str, block: Node<'_>) -> Vec<Diagnostic> {
    let Some(name) = block.get("append_to_rule").and_then(|s| s.as_str()) else {
        return Vec::new();
    };
    if name.trim().is_empty() {
        return Vec::new();
    }
    // With a snapshot, the rule must be one each tenant has (sysdig-1.1 1.7).
    let tenants = block_tenants(block);
    let lacking: Vec<&str> = tenants
        .iter()
        .filter(|(_, names)| !names.rules.contains(name))
        .map(|(tenant, _)| tenant.as_str())
        .collect();
    if tenants.is_empty() && Catalog::cached().rules.contains_key(name)
        || !tenants.is_empty() && lacking.is_empty()
    {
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
    let mut d = if tenants.is_empty() {
        Diagnostic::warning(
            codes::FALCO_UNKNOWN_RULE,
            format!(
                "`{name}` is not a rule of the Falco default rules: Falco refuses to append to it, and on Sysdig it must be a rule the tenant has"
            ),
            range,
        )
    } else {
        Diagnostic::error(
            codes::FALCO_UNKNOWN_RULE,
            format!(
                "`{name}` is not a rule of the snapshot of {}: Sysdig refuses to append to a rule its tenant lacks",
                opentide_falco::tenants_shown(&lacking)
            ),
            range,
        )
    }
    .with_field_path(field_path.clone());
    let candidates: Vec<&str> = if tenants.is_empty() {
        Catalog::cached().rules.keys().map(String::as_str).collect()
    } else {
        tenants
            .iter()
            .flat_map(|(_, names)| names.rules.iter().map(String::as_str))
            .collect()
    };
    if let Some(near) = opentide_falco::near_miss(name, candidates.into_iter())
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
    use super::{
        block_tenants, falco_context, value_span, with_falco_definitions, with_sysdig_tenants,
    };
    use opentide_core::sysdig::{FalcoWorkspace, TenantNames, Tenants};
    use std::sync::Arc;

    /// #3493 (c): a nested `None` (a host with no snapshot of its own) keeps
    /// the enclosing scope's tenants, a nested `Some` replaces them until it
    /// returns, and leaving the outer scope leaves none.
    #[test]
    fn a_nested_none_keeps_the_outer_scopes_tenants() {
        let tenants = |names: &[&str]| -> Arc<Tenants> {
            Arc::new(
                names
                    .iter()
                    .map(|name| ((*name).to_owned(), Arc::new(TenantNames::default())))
                    .collect(),
            )
        };
        let object = crate::tide::yaml::parse("configurations:\n  sysdig:\n    source: syscall\n")
            .expect("the object");
        let block = object
            .node()
            .get("configurations")
            .and_then(|c| c.get("sysdig"))
            .expect("the block");
        let seen = || -> Vec<String> { block_tenants(block).into_iter().map(|(t, _)| t).collect() };
        assert!(seen().is_empty());
        with_sysdig_tenants(Some(tenants(&["eu3"])), || {
            assert_eq!(seen(), ["eu3"]);
            with_sysdig_tenants(None, || assert_eq!(seen(), ["eu3"]));
            with_sysdig_tenants(Some(tenants(&["us2"])), || assert_eq!(seen(), ["us2"]));
            assert_eq!(seen(), ["eu3"]);
        });
        assert!(seen().is_empty());
        with_sysdig_tenants(None, || assert!(seen().is_empty()));
    }

    /// With the workspace's definitions in scope, a block's context carries
    /// the tenants its `tenants` key names, which the definitions must deploy
    /// to without a snapshot; a block that names none, or a context with no
    /// workspace in scope, carries none.
    #[test]
    fn a_blocks_named_tenants_reach_its_context_inside_a_workspace() {
        let named = "configurations:\n  sysdig:\n    source: syscall\n    tenants:\n      - us2\n      - eu3\n    condition: x\n";
        let unnamed = "configurations:\n  sysdig:\n    source: syscall\n    condition: x\n";
        let path: Vec<String> = ["configurations", "sysdig", "condition"]
            .iter()
            .map(|p| (*p).to_owned())
            .collect();
        let workspace = Arc::new(FalcoWorkspace {
            definitions: Arc::from([]),
            tenants: vec!["eu3".to_owned(), "us2".to_owned(), "ap1".to_owned()],
        });
        with_falco_definitions(Some(workspace), || {
            let ctx = falco_context(named, &path);
            assert_eq!(
                ctx.block_tenants,
                Some(vec!["us2".to_owned(), "eu3".to_owned()])
            );
            assert_eq!(ctx.configured_tenants, ["eu3", "us2", "ap1"]);
            assert_eq!(falco_context(unnamed, &path).block_tenants, None);
        });
        assert_eq!(falco_context(named, &path).block_tenants, None);
    }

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
