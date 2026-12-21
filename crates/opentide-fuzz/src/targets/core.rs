//! The core crate's text and JSON, and catalog ingestion (#2781).
//!
//! Three targets, each one function of the input that picks a facet with its
//! first byte (so a saved input names what it exercises, and a fuzzer's
//! mutation of that byte moves between facets):
//!
//! - `core`: [`opentide_core::json::Json`], `text`, `ids`, `duration` and the
//!   UTF-16 positions (`primitives`), the node tree's
//!   [`Builder`](opentide_core::tree::Builder) with its depth limit
//!   (`builder`), and the SDK's `Workspace::from_files` (`sdk`).
//! - `catalogs`: `install_catalog`, `install_tide_fields`,
//!   `DeclaredDatasets::from_visibility`, `glob_matches`, `declare_dataset`
//!   and `elastic_tenants` on drawn `fields.json`, `visibility.toml` and
//!   `elastic.toml` (`catalogs`).
//! - `dataset`: the embedded datasets' container (`opentide_dataset`) on blobs
//!   it did not write (`dataset`).

#![expect(
    clippy::cast_possible_truncation,
    clippy::cast_precision_loss,
    clippy::expect_used,
    clippy::string_slice,
    reason = "a fuzz target panics on a broken statement, which is its verdict; its offsets are of texts it cut at a character boundary, its numbers are compared as the product writes them"
)]

use crate::Target;

mod builder;
mod catalogs;
mod dataset;
mod durations;
mod helpers;
mod ids;
mod json;
mod positions;
mod primitives;
mod sdk;
mod text;

/// The core targets.
pub const TARGETS: &[Target] = &[
    Target {
        name: "core",
        format: 1,
        run: primitives::core,
    },
    Target {
        name: "catalogs",
        format: 1,
        run: catalogs::catalogs,
    },
    Target {
        name: "dataset",
        format: 1,
        run: dataset::dataset,
    },
];
