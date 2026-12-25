//! `cargo xtask check-layers`: every dependency between workspace crates
//! points down the layer table.
//!
//! The table (`xtask/layers.toml`) lists the layers of plan §4 from the bottom
//! up, each split into tiers from the bottom up. A crate's rank is its layer,
//! then its tier. A crate may depend only on a crate of strictly lower rank: a
//! lower layer, or a lower tier of its own layer. Normal, build and dev
//! dependencies all count, whatever their target. Every workspace member must
//! be placed exactly once, and every crate the table places must be a member.
//!
//! A layer may also name the only workspace crates its crates may depend on
//! (`may_depend_on`): the bindings and hosts wrap the `opentide` facade and
//! nothing else from the workspace (UC-5.1, #836). Crates outside the
//! workspace (their build tooling: pyo3, napi, wasm-bindgen) are not edges, so
//! the rule leaves them alone.

use serde::Deserialize;
use std::collections::BTreeMap;
use std::fmt;
use std::path::PathBuf;

/// The layer table, as `xtask/layers.toml` writes it.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LayerTable {
    /// Dependencies outside the workspace no crate may declare, of any kind: a
    /// package name, or a prefix ending in `*` (`pyo3-*`). The engine's crates
    /// are free of the hosts' build tooling, so no host's shape comes back into
    /// them (ADR 0018); `external_ok` names the crates that are the hosts.
    #[serde(default)]
    pub forbid_external: Vec<String>,
    /// The crates `forbid_external` does not apply to: the Python binding (the
    /// one crate with PyO3) and the tooling that reads its extension.
    #[serde(default)]
    pub external_ok: Vec<String>,
    /// The layers, from the bottom up.
    pub layer: Vec<Layer>,
}

/// One layer of the table.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Layer {
    /// The layer's name (`foundation`, `domain`, ...).
    pub name: String,
    /// The layer's crates by package name, in tiers from the bottom up. A
    /// layer no crate is in yet has none.
    #[serde(default)]
    pub tiers: Vec<Vec<String>>,
    /// The only workspace crates this layer's crates may depend on, of any
    /// kind, when the layer narrows the downward rule; `None` when any crate
    /// of a lower place will do.
    #[serde(default)]
    pub may_depend_on: Option<Vec<String>>,
    /// Workspace crates a crate of a layer that narrows the downward rule may
    /// depend on besides `may_depend_on`, by crate (`opentide-native =
    /// ["opentide-schema"]`): an exception of one crate, not of the layer.
    #[serde(default)]
    pub also_may_depend_on: BTreeMap<String, Vec<String>>,
}

impl LayerTable {
    /// Reads a layer table from its TOML text.
    ///
    /// # Errors
    ///
    /// The text is not TOML, or not a table of `[[layer]]` entries with a
    /// `name` and `tiers`.
    pub fn parse(text: &str) -> Result<Self, toml::de::Error> {
        let table: Self = toml::from_str(text)?;
        for layer in &table.layer {
            for krate in layer.also_may_depend_on.keys() {
                let placed = layer.tiers.iter().flatten().any(|name| name == krate);
                if !placed || layer.may_depend_on.is_none() {
                    return Err(<toml::de::Error as serde::de::Error>::custom(format!(
                        "`also_may_depend_on` names `{krate}`, which is not a crate of the \
                         `{}` layer, or the layer does not narrow its dependencies \
                         (`may_depend_on`)",
                        layer.name
                    )));
                }
            }
        }
        Ok(table)
    }
}

/// The part of `cargo metadata --format-version 1 --no-deps` the check reads.
#[derive(Debug, Deserialize)]
pub struct Metadata {
    /// The workspace's packages.
    pub packages: Vec<Package>,
    /// The ids of the packages that are workspace members.
    pub workspace_members: Vec<String>,
    /// The workspace's root directory. cargo always prints it; a hand-written
    /// document may leave it out.
    #[serde(default)]
    pub workspace_root: Option<PathBuf>,
}

impl Metadata {
    /// Reads the JSON document `cargo metadata --format-version 1` prints.
    ///
    /// # Errors
    ///
    /// The text is not that document.
    pub fn parse(json: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(json)
    }

    /// The workspace's layer table, `xtask/layers.toml` under its root, or
    /// `None` when the metadata does not name the root.
    pub fn layer_table(&self) -> Option<PathBuf> {
        Some(
            self.workspace_root
                .as_ref()?
                .join("xtask")
                .join("layers.toml"),
        )
    }
}

/// A package of the metadata.
#[derive(Debug, Deserialize)]
pub struct Package {
    /// Cargo's package id, as `workspace_members` lists it.
    pub id: String,
    /// The package name.
    pub name: String,
    /// Every dependency the manifest declares, of every kind and target.
    pub dependencies: Vec<Dependency>,
}

/// A dependency a manifest declares.
#[derive(Debug, Deserialize)]
pub struct Dependency {
    /// The package depended on. A renamed dependency keeps the package's
    /// name here; its alias is in `rename`, which the check ignores.
    pub name: String,
    /// `None` for a normal dependency, `"dev"` or `"build"` otherwise.
    pub kind: Option<String>,
}

/// The kind of a dependency.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DepKind {
    /// `[dependencies]`.
    Normal,
    /// `[build-dependencies]`.
    Build,
    /// `[dev-dependencies]`.
    Dev,
}

impl DepKind {
    fn of(dependency: &Dependency) -> Self {
        match dependency.kind.as_deref() {
            Some("build") => Self::Build,
            Some("dev") => Self::Dev,
            _ => Self::Normal,
        }
    }
}

impl fmt::Display for DepKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Normal => "normal",
            Self::Build => "build",
            Self::Dev => "dev",
        })
    }
}

/// Where the table places a crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    /// The layer's name.
    pub layer_name: String,
    /// The layer's index, from 0 at the bottom.
    pub layer: usize,
    /// The tier's index within the layer, from 0 at the bottom.
    pub tier: usize,
}

impl Place {
    fn rank(&self) -> (usize, usize) {
        (self.layer, self.tier)
    }
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} tier {}", self.layer_name, self.tier)
    }
}

/// A breach of the layer table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Violation {
    /// A workspace member the table does not place.
    Unplaced {
        /// The member's package name.
        krate: String,
    },
    /// A crate the table places that is not a workspace member.
    Stale {
        /// The name the table gives.
        krate: String,
    },
    /// A crate the table places more than once.
    Duplicate {
        /// The crate's package name.
        krate: String,
    },
    /// A dependency on a crate of the same rank or a higher one.
    NotDownward {
        /// The crate that declares the dependency.
        from: String,
        /// Where `from` is placed.
        from_place: Place,
        /// The crate depended on.
        to: String,
        /// Where `to` is placed.
        to_place: Place,
        /// The dependency's kind.
        kind: DepKind,
    },
    /// A dependency of a layer that names its only dependencies (the
    /// bindings: the facade alone) on a workspace crate it does not name.
    NotAllowed {
        /// The crate that declares the dependency.
        from: String,
        /// The layer `from` is in.
        layer: String,
        /// The crate depended on.
        to: String,
        /// The dependency's kind.
        kind: DepKind,
        /// The workspace crates the layer may depend on.
        allowed: Vec<String>,
    },
    /// A dependency of a crate whose layer forbids it (`forbid_external`).
    Forbidden {
        /// The crate that declares the dependency.
        from: String,
        /// The layer `from` is in.
        layer: String,
        /// The package depended on.
        to: String,
        /// The dependency's kind.
        kind: DepKind,
    },
}

impl fmt::Display for Violation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unplaced { krate } => write!(
                f,
                "`{krate}` is a workspace member the layer table does not place: \
                 add it to a layer (plan §4) and say why in the change"
            ),
            Self::Stale { krate } => write!(
                f,
                "the layer table places `{krate}`, which is not a workspace member: remove it"
            ),
            Self::Duplicate { krate } => {
                write!(f, "the layer table places `{krate}` more than once")
            }
            Self::NotDownward {
                from,
                from_place,
                to,
                to_place,
                kind,
            } => {
                let direction = if to_place.rank() == from_place.rank() {
                    "the same tier"
                } else {
                    "a higher place"
                };
                write!(
                    f,
                    "`{from}` ({from_place}) has a {kind} dependency on `{to}` ({to_place}), \
                     {direction}: a crate may depend only on crates of a lower layer, \
                     or of a lower tier of its own layer"
                )
            }
            Self::NotAllowed {
                from,
                layer,
                to,
                kind,
                allowed,
            } => {
                let allowed = allowed
                    .iter()
                    .map(|krate| format!("`{krate}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(
                    f,
                    "`{from}` ({layer}) has a {kind} dependency on `{to}`: a crate of the \
                     {layer} layer may depend only on {allowed} from the workspace; add what \
                     it needs to the facade's API instead"
                )
            }
            Self::Forbidden {
                from,
                layer,
                to,
                kind,
            } => write!(
                f,
                "`{from}` ({layer}) has a {kind} dependency on `{to}`, which no crate of the \
                 {layer} layer may have: a host's binding belongs in bindings/ (ADR 0018), \
                 never in an engine crate"
            ),
        }
    }
}

/// What the check found.
#[derive(Debug, Default)]
pub struct Report {
    /// The workspace members.
    pub crates: usize,
    /// The layers of the table.
    pub layers: usize,
    /// The dependencies between workspace members, counted per declaration.
    pub edges: usize,
    /// Every breach, in a stable order.
    pub violations: Vec<Violation>,
}

impl Report {
    /// Whether the workspace follows the table.
    pub fn passed(&self) -> bool {
        self.violations.is_empty()
    }
}

/// Whether `name` is `pattern`, or starts with it when it ends in `*`.
fn matches_name(pattern: &str, name: &str) -> bool {
    pattern
        .strip_suffix('*')
        .map_or(pattern == name, |prefix| name.starts_with(prefix))
}

/// Reports `dependency` of `name` when the table forbids it.
fn forbid(
    table: &LayerTable,
    name: &str,
    dependency: &Dependency,
    places: &BTreeMap<&str, Place>,
    report: &mut Report,
) {
    if !table.external_ok.iter().any(|ok| ok == name)
        && table
            .forbid_external
            .iter()
            .any(|pattern| matches_name(pattern, &dependency.name))
        && let Some(from_place) = places.get(name)
    {
        report.violations.push(Violation::Forbidden {
            from: name.to_string(),
            layer: from_place.layer_name.clone(),
            to: dependency.name.clone(),
            kind: DepKind::of(dependency),
        });
    }
}

/// Checks the workspace that `metadata` describes against `table`.
pub fn check(table: &LayerTable, metadata: &Metadata) -> Report {
    let mut report = Report {
        layers: table.layer.len(),
        ..Report::default()
    };

    let members: BTreeMap<&str, &Package> = metadata
        .packages
        .iter()
        .filter(|package| metadata.workspace_members.contains(&package.id))
        .map(|package| (package.name.as_str(), package))
        .collect();
    report.crates = members.len();

    let mut places: BTreeMap<&str, Place> = BTreeMap::new();
    let mut only: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for (layer_index, layer) in table.layer.iter().enumerate() {
        for (tier_index, tier) in layer.tiers.iter().enumerate() {
            for krate in tier {
                let place = Place {
                    layer_name: layer.name.clone(),
                    layer: layer_index,
                    tier: tier_index,
                };
                if let Some(allowed) = &layer.may_depend_on {
                    let mut allowed = allowed.clone();
                    if let Some(also) = layer.also_may_depend_on.get(krate) {
                        allowed.extend(also.iter().cloned());
                    }
                    only.insert(krate.as_str(), allowed);
                }
                if places.insert(krate.as_str(), place).is_some() {
                    report.violations.push(Violation::Duplicate {
                        krate: krate.clone(),
                    });
                }
            }
        }
    }

    for krate in places.keys().filter(|krate| !members.contains_key(*krate)) {
        report.violations.push(Violation::Stale {
            krate: (*krate).to_string(),
        });
    }
    for krate in table
        .external_ok
        .iter()
        .filter(|krate| !members.contains_key(krate.as_str()))
    {
        report.violations.push(Violation::Stale {
            krate: krate.clone(),
        });
    }
    for krate in members.keys().filter(|krate| !places.contains_key(*krate)) {
        report.violations.push(Violation::Unplaced {
            krate: (*krate).to_string(),
        });
    }

    for (name, package) in &members {
        for dependency in &package.dependencies {
            forbid(table, name, dependency, &places, &mut report);
            // Only dependencies on workspace members are edges of the table;
            // crates.io and git dependencies are not placed.
            if !members.contains_key(dependency.name.as_str()) {
                continue;
            }
            // A dev-dependency of a crate on itself turns a feature on for its
            // own tests: no edge between two crates, so nothing to place.
            if dependency.name == *name && DepKind::of(dependency) == DepKind::Dev {
                continue;
            }
            report.edges += 1;
            // An unplaced crate is reported once, above, not per edge.
            let (Some(from_place), Some(to_place)) =
                (places.get(name), places.get(dependency.name.as_str()))
            else {
                continue;
            };
            if to_place.rank() >= from_place.rank() {
                report.violations.push(Violation::NotDownward {
                    from: (*name).to_string(),
                    from_place: from_place.clone(),
                    to: dependency.name.clone(),
                    to_place: to_place.clone(),
                    kind: DepKind::of(dependency),
                });
            } else if let Some(allowed) = only
                .get(name)
                .filter(|allowed| !allowed.contains(&dependency.name))
            {
                report.violations.push(Violation::NotAllowed {
                    from: (*name).to_string(),
                    layer: from_place.layer_name.clone(),
                    to: dependency.name.clone(),
                    kind: DepKind::of(dependency),
                    allowed: allowed.clone(),
                });
            }
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// The table the repository checks against.
    const REPOSITORY_TABLE: &str = include_str!("../layers.toml");

    /// Crates, each with its dependencies on other packages as `(name, kind)`,
    /// where kind is `None`, `Some("dev")` or `Some("build")`.
    type Entry<'a> = (&'a str, &'a [(&'a str, Option<&'a str>)]);

    type Graph<'a> = [(&'a str, &'a [(&'a str, Option<&'a str>)])];

    /// The metadata `cargo metadata` would print for `crates`.
    fn metadata(crates: &Graph<'_>) -> Metadata {
        let packages: Vec<_> = crates
            .iter()
            .map(|(name, deps)| {
                json!({
                    "id": format!("path+file:///ws/{name}#0.1.0"),
                    "name": name,
                    "dependencies": deps
                        .iter()
                        .map(|(dep, kind)| json!({"name": dep, "kind": kind, "rename": null, "target": null}))
                        .collect::<Vec<_>>(),
                })
            })
            .collect();
        let members: Vec<_> = crates
            .iter()
            .map(|(name, _)| format!("path+file:///ws/{name}#0.1.0"))
            .collect();
        Metadata::parse(&json!({"packages": packages, "workspace_members": members}).to_string())
            .expect("synthetic metadata")
    }

    fn table(text: &str) -> LayerTable {
        LayerTable::parse(text).expect("synthetic table")
    }

    /// core < syntax (one layer, two tiers) < lsp (a layer above).
    const SMALL: &str = r#"
        [[layer]]
        name = "foundation"
        tiers = [["core"], ["syntax", "highlight"]]

        [[layer]]
        name = "application"
        tiers = [["lsp"]]
    "#;

    #[test]
    fn dependencies_on_lower_layers_and_lower_tiers_pass() {
        let report = check(
            &table(SMALL),
            &metadata(&[
                ("core", &[("serde", None)]),
                ("syntax", &[("core", None)]),
                ("highlight", &[("core", None)]),
                (
                    "lsp",
                    &[
                        ("syntax", None),
                        ("core", Some("dev")),
                        ("highlight", Some("build")),
                    ],
                ),
            ]),
        );
        assert_eq!(report.violations, []);
        assert!(report.passed());
        assert_eq!((report.crates, report.layers, report.edges), (4, 2, 5));
    }

    #[test]
    fn a_dev_dependency_on_itself_is_not_an_edge_and_a_normal_one_fails() {
        let crates: &Graph<'_> = &[
            ("core", &[]),
            ("syntax", &[("core", None), ("syntax", Some("dev"))]),
            ("highlight", &[]),
            ("lsp", &[]),
        ];
        let report = check(&table(SMALL), &metadata(crates));
        assert_eq!(report.violations, []);
        assert_eq!(report.edges, 1);

        let crates: &Graph<'_> = &[
            ("core", &[]),
            ("syntax", &[("syntax", None)]),
            ("highlight", &[("highlight", Some("build"))]),
            ("lsp", &[]),
        ];
        let report = check(&table(SMALL), &metadata(crates));
        assert_eq!(report.violations.len(), 2, "{:?}", report.violations);
    }

    #[test]
    fn an_upward_dependency_fails() {
        let report = check(
            &table(SMALL),
            &metadata(&[
                ("core", &[("lsp", None)]),
                ("syntax", &[]),
                ("highlight", &[]),
                ("lsp", &[("core", None)]),
            ]),
        );
        assert!(!report.passed());
        assert_eq!(report.violations.len(), 1);
        let violation = &report.violations[0];
        assert!(matches!(
            violation,
            Violation::NotDownward { from, to, kind: DepKind::Normal, .. }
                if from == "core" && to == "lsp"
        ));
        assert_eq!(
            violation.to_string(),
            "`core` (foundation tier 0) has a normal dependency on `lsp` (application tier 0), \
             a higher place: a crate may depend only on crates of a lower layer, \
             or of a lower tier of its own layer"
        );
    }

    #[test]
    fn an_upward_dev_or_build_dependency_fails_too() {
        let report = check(
            &table(SMALL),
            &metadata(&[
                ("core", &[("lsp", Some("dev")), ("syntax", Some("build"))]),
                ("syntax", &[]),
                ("highlight", &[]),
                ("lsp", &[]),
            ]),
        );
        let kinds: Vec<_> = report
            .violations
            .iter()
            .map(|violation| match violation {
                Violation::NotDownward { kind, .. } => Some(*kind),
                _ => None,
            })
            .collect();
        assert_eq!(kinds, [Some(DepKind::Dev), Some(DepKind::Build)]);
    }

    #[test]
    fn a_dependency_within_one_tier_fails() {
        let report = check(
            &table(SMALL),
            &metadata(&[
                ("core", &[]),
                ("syntax", &[("highlight", None)]),
                ("highlight", &[]),
                ("lsp", &[]),
            ]),
        );
        assert_eq!(report.violations.len(), 1);
        assert!(report.violations[0].to_string().contains("the same tier"));
    }

    #[test]
    fn a_dependency_on_a_higher_tier_of_the_same_layer_fails() {
        let report = check(
            &table(SMALL),
            &metadata(&[
                ("core", &[("syntax", None)]),
                ("syntax", &[]),
                ("highlight", &[]),
                ("lsp", &[]),
            ]),
        );
        assert_eq!(report.violations.len(), 1);
        assert!(report.violations[0].to_string().contains("a higher place"));
    }

    #[test]
    fn a_member_the_table_does_not_place_fails() {
        let report = check(
            &table(SMALL),
            &metadata(&[
                ("core", &[]),
                ("syntax", &[]),
                ("highlight", &[]),
                ("lsp", &[]),
                ("xtask", &[("lsp", None)]),
            ]),
        );
        assert_eq!(
            report.violations,
            [Violation::Unplaced {
                krate: "xtask".into()
            }]
        );
    }

    #[test]
    fn a_placed_crate_that_is_not_a_member_fails() {
        let report = check(
            &table(SMALL),
            &metadata(&[("core", &[]), ("syntax", &[]), ("lsp", &[])]),
        );
        assert_eq!(
            report.violations,
            [Violation::Stale {
                krate: "highlight".into()
            }]
        );
    }

    #[test]
    fn a_crate_placed_twice_fails() {
        let report = check(
            &table(
                r#"
                [[layer]]
                name = "foundation"
                tiers = [["core"], ["core"]]
                "#,
            ),
            &metadata(&[("core", &[])]),
        );
        assert_eq!(
            report.violations,
            [Violation::Duplicate {
                krate: "core".into()
            }]
        );
    }

    #[test]
    fn dependencies_outside_the_workspace_are_not_edges() {
        let report = check(
            &table(SMALL),
            &metadata(&[
                ("core", &[("serde", None), ("cc", Some("build"))]),
                ("syntax", &[]),
                ("highlight", &[]),
                ("lsp", &[]),
            ]),
        );
        assert!(report.passed());
        assert_eq!(report.edges, 0);
    }

    #[test]
    fn a_package_that_is_not_a_member_is_not_checked() {
        let mut metadata = metadata(&[
            ("core", &[]),
            ("syntax", &[]),
            ("highlight", &[]),
            ("lsp", &[]),
            ("fuzz", &[("lsp", None)]),
        ]);
        metadata
            .workspace_members
            .retain(|id| !id.contains("/fuzz#"));
        assert!(check(&table(SMALL), &metadata).passed());
    }

    #[test]
    fn the_layer_table_is_the_one_of_the_workspace_the_metadata_describes() {
        let mut metadata = metadata(&[("core", &[])]);
        assert_eq!(metadata.layer_table(), None);
        metadata.workspace_root = Some(PathBuf::from("/work/tree-b"));
        assert_eq!(
            metadata.layer_table(),
            Some(PathBuf::from("/work/tree-b/xtask/layers.toml"))
        );
        let printed = Metadata::parse(
            r#"{"packages": [], "workspace_members": [], "workspace_root": "/work/tree-c"}"#,
        )
        .expect("metadata");
        assert_eq!(
            printed.layer_table(),
            Some(PathBuf::from("/work/tree-c/xtask/layers.toml"))
        );
    }

    /// core < facade < bindings, which may depend on the facade alone.
    const NARROWED: &str = r#"
        [[layer]]
        name = "foundation"
        tiers = [["core"]]

        [[layer]]
        name = "facade"
        tiers = [["facade"]]

        [[layer]]
        name = "bindings"
        tiers = [["binding"]]
        may_depend_on = ["facade"]
    "#;

    #[test]
    fn a_narrowed_layer_may_depend_on_what_it_names_and_on_crates_outside_the_workspace() {
        let report = check(
            &table(NARROWED),
            &metadata(&[
                ("core", &[]),
                ("facade", &[("core", None)]),
                (
                    "binding",
                    &[
                        ("facade", None),
                        ("pyo3", None),
                        ("pyo3-build-config", Some("build")),
                    ],
                ),
            ]),
        );
        assert_eq!(report.violations, []);
    }

    const GUARDED: &str = r#"
        forbid_external = ["pyo3", "pyo3-*"]
        external_ok = ["binding"]

        [[layer]]
        name = "foundation"
        tiers = [["core"]]

        [[layer]]
        name = "bindings"
        tiers = [["binding", "other"]]
        may_depend_on = ["facade"]
        also_may_depend_on = { binding = ["core"] }
    "#;

    #[test]
    fn a_package_is_forbidden_by_name_or_prefix_in_any_dependency_section() {
        for (package, kind) in [
            ("pyo3", None),
            ("pyo3-build-config", Some("build")),
            ("pyo3-introspection", Some("dev")),
        ] {
            let report = check(
                &table(GUARDED),
                &metadata(&[
                    ("core", &[(package, kind)]),
                    ("binding", &[(package, kind)]),
                    ("other", &[]),
                ]),
            );
            assert_eq!(
                report.violations.len(),
                1,
                "{package}: the exempt crate may, `core` may not"
            );
            assert!(
                matches!(&report.violations[0], Violation::Forbidden { from, to, .. } if from == "core" && to == package),
                "{package}"
            );
        }
        let report = check(
            &table(GUARDED),
            &metadata(&[
                ("core", &[("pyo3_other_crate", None), ("serde", None)]),
                ("binding", &[]),
                ("other", &[]),
            ]),
        );
        assert_eq!(report.violations, []);
        assert!(
            Violation::Forbidden {
                from: "core".into(),
                layer: "foundation".into(),
                to: "pyo3".into(),
                kind: DepKind::Normal,
            }
            .to_string()
            .contains("never in an engine crate")
        );
    }

    #[test]
    fn a_crate_that_is_not_a_member_cannot_be_exempt_and_an_unplaced_exception_is_refused() {
        let report = check(&table(GUARDED), &metadata(&[("core", &[]), ("other", &[])]));
        assert!(report.violations.contains(&Violation::Stale {
            krate: "binding".into()
        }));
        let unknown = GUARDED.replace("{ binding = [\"core\"] }", "{ nothing = [\"core\"] }");
        assert!(LayerTable::parse(&unknown).is_err());
        let unnarrowed = GUARDED.replace("may_depend_on = [\"facade\"]\n", "");
        assert!(LayerTable::parse(&unnarrowed).is_err());
    }

    #[test]
    fn the_repository_table_keeps_pyo3_out_of_every_crate_but_the_python_binding() {
        let table = table(REPOSITORY_TABLE);
        assert!(
            table
                .forbid_external
                .iter()
                .any(|pattern| matches_name(pattern, "pyo3"))
        );
        assert!(
            table
                .forbid_external
                .iter()
                .any(|pattern| matches_name(pattern, "pyo3-build-config"))
        );
        assert_eq!(table.external_ok, ["opentide-native", "xtask"]);
        // Every placed crate with PyO3 fails but those two (wasm and node included).
        let crates: Vec<&str> = table
            .layer
            .iter()
            .flat_map(|layer| layer.tiers.iter().flatten().map(String::as_str))
            .collect();
        for krate in &crates {
            let graph: Vec<Entry<'_>> = crates
                .iter()
                .map(|name| {
                    (
                        *name,
                        if name == krate {
                            &[("pyo3", None)][..]
                        } else {
                            &[][..]
                        },
                    )
                })
                .collect();
            let forbidden = check(&table, &metadata(&graph))
                .violations
                .iter()
                .any(|violation| matches!(violation, Violation::Forbidden { .. }));
            assert_eq!(
                forbidden,
                !table.external_ok.iter().any(|ok| ok == krate),
                "{krate}"
            );
        }
    }

    #[test]
    fn one_crate_of_a_narrowed_layer_may_name_more_than_the_layer_does() {
        let report = check(
            &table(GUARDED),
            &metadata(&[
                ("core", &[]),
                ("binding", &[("core", None)]),
                ("other", &[("core", None)]),
            ]),
        );
        assert_eq!(
            report.violations,
            [Violation::NotAllowed {
                from: "other".into(),
                layer: "bindings".into(),
                to: "core".into(),
                kind: DepKind::Normal,
                allowed: vec!["facade".into()],
            }]
        );
    }

    #[test]
    fn a_narrowed_layer_fails_a_downward_dependency_it_does_not_name() {
        let report = check(
            &table(NARROWED),
            &metadata(&[
                ("core", &[]),
                ("facade", &[("core", None)]),
                ("binding", &[("facade", None), ("core", Some("dev"))]),
            ]),
        );
        assert_eq!(
            report.violations,
            [Violation::NotAllowed {
                from: "binding".into(),
                layer: "bindings".into(),
                to: "core".into(),
                kind: DepKind::Dev,
                allowed: vec!["facade".into()],
            }]
        );
        assert_eq!(
            report.violations[0].to_string(),
            "`binding` (bindings) has a dev dependency on `core`: a crate of the bindings \
             layer may depend only on `facade` from the workspace; add what it needs to the \
             facade's API instead"
        );
    }

    #[test]
    fn the_table_rejects_unknown_keys() {
        assert!(LayerTable::parse("[[layer]]\nname = \"x\"\ncrates = [\"a\"]\n").is_err());
    }

    /// Today's workspace graph: each member with its dependencies on other
    /// members (from `cargo metadata`). `cargo xtask check-layers` reads the
    /// real graph; this copy lets a unit test change it.
    const WORKSPACE: &Graph<'static> = &[
        // The Verus proofs' shared ghost specs (#2588): no workspace dependency.
        ("opentide-semantics", &[("vstd", None)]),
        ("opentide-spec", &[("vstd", None)]),
        // The detection MIR (#4515), and what its proofs take as given of doubles
        // and of characters (#5234).
        (
            "opentide-real",
            &[("opentide-semantics", None), ("vstd", None)],
        ),
        (
            "opentide-unicode",
            &[("opentide-semantics", None), ("vstd", None)],
        ),
        (
            "opentide-zones",
            &[
                ("jiff-tzdb", None),
                ("opentide-semantics", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-mir",
            &[
                ("opentide-real", None),
                ("opentide-semantics", None),
                ("opentide-spec", None),
                ("opentide-unicode", None),
                ("opentide-zones", None),
                ("vstd", None),
            ],
        ),
        ("opentide-core", &[("opentide-spec", None), ("vstd", None)]),
        // The embedded datasets' container and decoder (#1743): no workspace dependency.
        ("opentide-dataset", &[("vstd", None)]),
        ("opentide-parse", &[("opentide-spec", None), ("vstd", None)]),
        ("opentide-highlight", &[("opentide-core", None)]),
        ("opentide-ecs", &[("opentide-core", None), ("vstd", None)]),
        // The OCSF catalog (#4132): beside opentide-ecs, read by the Datadog engine.
        (
            "opentide-ocsf",
            &[("opentide-core", None), ("opentide-dataset", None)],
        ),
        (
            "opentide-kql",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-spl",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-kuery",
            &[
                ("opentide-core", None),
                ("opentide-ecs", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-lucene",
            &[
                ("opentide-core", None),
                ("opentide-ecs", None),
                ("opentide-kuery", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-falco",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-cql",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-yara",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-yaral",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-exabeam",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-datadog",
            &[
                ("opentide-core", None),
                ("opentide-ocsf", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-s1ql",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
            ],
        ),
        (
            "opentide-sigma",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
            ],
        ),
        (
            "opentide-leql",
            &[
                ("opentide-core", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
            ],
        ),
        (
            "opentide-esql",
            &[
                ("opentide-core", None),
                ("opentide-ecs", None),
                ("opentide-lucene", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
            ],
        ),
        (
            "opentide-eql",
            &[
                ("opentide-core", None),
                ("opentide-ecs", None),
                ("opentide-lucene", None),
                ("opentide-parse", None),
                ("opentide-highlight", None),
            ],
        ),
        (
            "opentide-analysis",
            &[
                ("opentide-core", None),
                ("opentide-highlight", None),
                ("opentide-kql", None),
                ("opentide-spl", None),
                ("opentide-esql", None),
                ("opentide-eql", None),
                ("opentide-kuery", None),
                ("opentide-lucene", None),
                ("opentide-falco", None),
                ("opentide-cql", None),
                ("opentide-exabeam", None),
                ("opentide-datadog", None),
                ("opentide-s1ql", None),
                ("opentide-sigma", None),
                ("opentide-yara", None),
                ("opentide-yaral", None),
                ("opentide-ecs", None),
                ("opentide-schema", None),
                ("opentide-dataset", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-lsp",
            &[
                ("opentide-core", None),
                ("opentide-analysis", None),
                ("opentide-highlight", None),
                ("opentide-kql", None),
                ("opentide-spl", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-wasm",
            &[("opentide", None), ("wasm-bindgen", None)],
        ),
        (
            "opentide-native",
            &[
                ("opentide", None),
                ("pyo3", None),
                ("pyo3-build-config", Some("build")),
            ],
        ),
        (
            "xtask",
            &[
                ("opentide-schema", None),
                ("opentide-workspace", None),
                ("xtask-verus", None),
            ],
        ),
        ("xtask-verus", &[]),
        ("opentide-fuzz", &[]),
        ("opentide-fuzz-engine", &[]),
        ("opentide-ci-anchor", &[]),
        (
            "opentide-schema",
            &[
                ("opentide-core", None),
                ("opentide-schema-derive", None),
                ("vstd", None),
            ],
        ),
        ("opentide-schema-derive", &[]),
        ("opentide-cli", &[("vstd", None)]),
        (
            "opentide-cassette",
            &[("opentide-core", None), ("vstd", None)],
        ),
        (
            "opentide-connectors",
            &[("opentide-workspace", None), ("vstd", None)],
        ),
        (
            "opentide-workspace",
            &[
                ("opentide-schema", None),
                ("opentide-spec", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-lower",
            &[
                ("opentide-core", None),
                ("opentide-cql", None),
                ("opentide-datadog", None),
                ("opentide-dataset", None),
                ("opentide-ecs", None),
                ("opentide-eql", None),
                ("opentide-esql", None),
                ("opentide-exabeam", None),
                ("opentide-falco", None),
                ("opentide-kql", None),
                ("opentide-kuery", None),
                ("opentide-lucene", None),
                ("opentide-mir", None),
                ("opentide-parse", None),
                ("opentide-s1ql", None),
                ("opentide-semantics", None),
                ("opentide-sigma", None),
                ("opentide-spl", None),
                ("opentide-yaral", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide-compile",
            &[
                ("opentide-core", None),
                ("opentide-lower", None),
                ("opentide-schema", None),
                ("opentide-spec", None),
                ("opentide-workspace", None),
                ("vstd", None),
            ],
        ),
        (
            "opentide",
            &[
                ("opentide-schema", None),
                ("opentide-workspace", None),
                ("opentide-compile", None),
                ("opentide-cli", None),
                ("opentide-lsp", None),
            ],
        ),
        (
            "opentide-node",
            &[
                ("opentide", None),
                ("napi", None),
                ("napi-build", Some("build")),
            ],
        ),
    ];

    /// Where `name` is in a copy of [`WORKSPACE`].
    fn index(crates: &Graph<'_>, name: &str) -> usize {
        crates.iter().position(|(krate, _)| *krate == name).unwrap()
    }

    #[test]
    fn the_repository_table_places_todays_workspace() {
        let report = check(&table(REPOSITORY_TABLE), &metadata(WORKSPACE));
        assert_eq!(report.violations, []);
        assert_eq!(report.crates, 46);
    }

    #[test]
    fn the_repository_table_fails_a_deliberate_upward_dependency() {
        // opentide-core (foundation) on opentide-lsp (application).
        let mut crates = WORKSPACE.to_vec();
        let at = index(&crates, "opentide-core");
        crates[at] = ("opentide-core", &[("opentide-lsp", None)]);
        let report = check(&table(REPOSITORY_TABLE), &metadata(&crates));
        assert_eq!(report.violations.len(), 1);
        assert!(matches!(
            &report.violations[0],
            Violation::NotDownward { from, to, from_place, to_place, .. }
                if from == "opentide-core"
                    && to == "opentide-lsp"
                    && from_place.layer_name == "foundation"
                    && to_place.layer_name == "application"
        ));
    }

    #[test]
    fn the_repository_table_fails_a_query_engine_on_its_own_tier() {
        // opentide-kql and opentide-spl share foundation tier 2.
        let mut crates = WORKSPACE.to_vec();
        let at = index(&crates, "opentide-kql");
        crates[at] = ("opentide-kql", &[("opentide-spl", None)]);
        let report = check(&table(REPOSITORY_TABLE), &metadata(&crates));
        assert_eq!(report.violations.len(), 1);
        assert!(report.violations[0].to_string().contains("the same tier"));
    }

    #[test]
    fn the_repository_table_fails_a_dependency_on_a_binding_or_on_xtask() {
        // opentide-lsp (application) on opentide-wasm (bindings), as a dev
        // dependency; opentide-analysis (domain) on xtask (tooling), as a build one.
        let mut crates = WORKSPACE.to_vec();
        let at = index(&crates, "opentide-lsp");
        crates[at] = ("opentide-lsp", &[("opentide-wasm", Some("dev"))]);
        let at = index(&crates, "opentide-analysis");
        crates[at] = ("opentide-analysis", &[("xtask", Some("build"))]);
        let report = check(&table(REPOSITORY_TABLE), &metadata(&crates));
        let edges: Vec<_> = report
            .violations
            .iter()
            .map(|violation| match violation {
                Violation::NotDownward { from, to, kind, .. } => {
                    format!("{from} -> {to} ({kind})")
                }
                other => other.to_string(),
            })
            .collect();
        assert_eq!(
            edges,
            [
                "opentide-analysis -> xtask (build)",
                "opentide-lsp -> opentide-wasm (dev)"
            ]
        );
    }

    #[test]
    fn the_repository_table_fails_a_binding_on_an_internal_crate() {
        // UC-5.1 (#836): opentide-native and opentide-wasm back on the
        // internal crates they used before the facade carried what they need.
        let mut crates = WORKSPACE.to_vec();
        let at = |name: &str| {
            crates
                .iter()
                .position(|(krate, _)| *krate == name)
                .expect("a member")
        };
        let (native, wasm) = (at("opentide-native"), at("opentide-wasm"));
        crates[native] = (
            "opentide-native",
            &[
                ("opentide", None),
                ("opentide-analysis", None),
                ("pyo3", None),
            ],
        );
        crates[wasm] = (
            "opentide-wasm",
            &[("opentide-lsp", None), ("opentide-highlight", Some("dev"))],
        );
        let report = check(&table(REPOSITORY_TABLE), &metadata(&crates));
        let edges: Vec<_> = report
            .violations
            .iter()
            .map(|violation| match violation {
                Violation::NotAllowed { from, to, kind, .. } => format!("{from} -> {to} ({kind})"),
                other => other.to_string(),
            })
            .collect();
        assert_eq!(
            edges,
            [
                "opentide-native -> opentide-analysis (normal)",
                "opentide-wasm -> opentide-lsp (normal)",
                "opentide-wasm -> opentide-highlight (dev)",
            ]
        );
    }
}
