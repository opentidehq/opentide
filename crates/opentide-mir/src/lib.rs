//! The detection MIR: the one language every detection query lowers to
//! (opentidehq/specifications, `specs/mir.md`; RFC 0045, #4515).
//!
//! The crate is proved in full. Every function is checked by Verus against
//! `opentide-semantics`, the formal definition; nothing here is assumed or
//! left out; and what a proof must take as given of the standard library is
//! in `opentide-spec`, `opentide-real`, `opentide-unicode` and
//! `opentide-zones`.
//!
//! So far it reads, checks and writes a module: [`read`] gives the one a text
//! writes when it is well formed, or what is wrong and where; [`Checked::write`]
//! gives a text that reads back as the same module; [`check`] says whether a
//! module made in Rust is well formed; and [`read_text`] reads any JSON.
//!
//! And it says what a module depends on: [`provenance`], the sources behind the
//! rows of a plan; [`reads()`], [`decides`] and [`lineage()`], the columns of
//! their events that its alerts, or one column, are made from; [`position`],
//! what a part stands under; and [`missing_in_place`], what becomes of a row
//! that lacks a tested value.
//!
//! And it runs a module: [`evaluate`] gives the alerts it raises over a trace, in
//! an [`Environment`], or what that environment [`Lacks`].
//!
//! Verus: out of scope (rule 1): the list of the modules; every function is in them, and proved
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    clippy::collapsible_if,
    clippy::collapsible_match,
    reason = "Verus reads no `let` in a condition of several"
)]
#![expect(
    clippy::bool_to_int_with_if,
    clippy::manual_is_multiple_of,
    clippy::manual_map,
    clippy::manual_range_contains,
    reason = "the function that would do it has no specification, or needs one for its closure"
)]
#![expect(
    clippy::ref_option,
    clippy::single_match,
    reason = "each part of a module is read as the formal definition writes it"
)]
#![cfg_attr(
    not(test),
    expect(
        clippy::wildcard_imports,
        reason = "all of it: a module's types, or what reads a part"
    )
)]
#![expect(
    clippy::ptr_arg,
    reason = "the formal view of a list is that of a `Vec`"
)]
#![expect(
    clippy::let_and_return,
    reason = "what a proof is given stands before a call that is a statement of its own"
)]
#![expect(
    clippy::large_enum_variant,
    reason = "a module has few parts, and a box would be one more thing to prove through"
)]

// Verus reads its specification of `char::from_u32`; a normal build, nothing.
use opentide_spec as _;

mod address;
mod aggregated;
mod aggregates;
mod alert;
mod alike;
#[cfg(verus_keep_ghost)]
mod among;
mod angles;
mod apart;
mod apply;
mod arcs;
mod arithmetic;
mod as_text;
mod asked;
mod behind;
mod big;
mod bounds;
mod boxed;
mod budget;
mod built;
mod by_key;
mod by_order;
mod called;
mod came;
mod canonical;
mod cap;
mod captures;
mod cast;
mod chained;
mod check;
mod checked;
mod chosen;
mod circle;
mod columns;
mod compared;
mod constant;
mod consumed;
mod converted;
mod dated;
mod dates;
mod decoded;
mod demand;
mod deviation;
mod digest;
mod double;
mod entered;
mod evaluate;
mod every;
mod explained;
mod exponents;
mod facts;
mod family;
mod fill;
mod fits;
mod form;
mod found;
mod framed;
mod free;
mod fresh;
mod gather;
mod gathered;
mod given;
mod going;
mod grid;
mod group;
mod grouping;
mod groups;
mod guard;
mod heights;
#[cfg(verus_keep_ghost)]
mod held;
mod history;
mod hours;
mod hunt;
mod indexed;
mod items;
mod join;
mod json;
mod keep;
mod key_order;
mod keyed;
mod leads;
mod leftover;
mod limit;
mod lineage;
mod lists;
mod logs;
mod lucene;
mod matches;
mod matching;
mod members;
mod merging;
mod missing;
mod module;
mod moment;
mod names;
mod nearest;
mod numeral;
mod occurred;
mod open;
mod opened;
mod opening;
mod option;
mod order;
mod ordered;
mod parsed;
mod part;
mod parted;
mod past;
mod path;
mod pattern;
mod perl;
mod picks;
mod place;
mod placed;
mod plans;
mod position;
mod price;
mod printed;
mod provenance;
mod quick;
mod quiet;
mod raising;
mod ranked;
mod ratio;
mod read;
mod readers;
mod reads;
mod real;
mod remains;
mod root;
mod rows;
mod rules;
mod scan;
mod schedule;
mod scope;
mod sequence;
mod session;
mod sessions;
mod settled;
mod shape;
mod shown;
mod sides;
mod simple;
mod size;
mod sized;
mod some_groups;
mod sorted_keys;
mod sorting;
mod source;
mod spread;
mod stand;
mod standing;
mod steps;
mod stirred;
mod sums;
mod suppressed;
mod table;
mod taken;
mod tall;
mod terms;
mod tested;
mod texts;
mod told;
mod tree;
mod turns;
mod unicode;
mod units;
mod unread;
mod value;
mod view;
mod waiting;
mod walk;
mod well;
mod whole;
mod window;
mod windowed;
mod worded;
mod wording;
mod words;
mod work;
mod write;
mod zone;

/// What a module's text is read with, for a lowering that reads the texts of a query: the
/// characters of a text, their other letter case and whether they have one, the digits in them, and the days of the
/// calendar.
pub mod spelled {
    pub use crate::moment::{day_of, days_of};
    pub use crate::numeral::writes_number;
    pub use crate::read::{characters, digits, part, whole};
    pub use crate::unicode::{cased, folds_as_ascii, has_case, one as mapped};
}

pub use address::{Network, network};
pub use arithmetic::{Operation, arithmetic, divide};
pub use as_text::as_text;
pub use asked::Asked;
pub use cast::cast;
pub use check::{Fault, Where, check};
#[cfg(verus_keep_ghost)]
pub use checked::is_form;
pub use checked::{Checked, TOO_DEEP, read};
pub use compared::{Comparison, Operator, compare};
pub use dated::{format_time, is_format, is_read_format, parse_time};
pub use dates::{date_diff, date_part, fixed_zone};
pub use decoded::{base64_decoded, hex_decoded, url_decoded};
pub use digest::hash;

pub use behind::Behind;
pub use budget::{DEFAULT_BUDGET, MOST_NESTED};
pub use called::call;
pub use captures::{Sought, Spans, find_matches};
pub use evaluate::{AlertRow, RaisedAlert, evaluate};
pub use given::{Answer, Answers, Ended, Environment, Lacks, Picks, Row};
pub use going::Read;
// For the crates that prove what they make of a value (opentide-lower's `seal`).
pub use json::{Json, Kind};
#[cfg(verus_keep_ghost)]
pub use json::{json, sized};
pub use keyed::keys_of;
pub use lists::{extreme, list_distinct, list_sort, present, slice};
pub use members::{coalesce, entries, get, list_concat, list_zip, most, to_json, type_name};
pub use missing::{InPlace, missing_in_place};
pub use module::*;
pub use moment::{duration, time};
pub use numeral::read_number;
pub use part::{Own, Part, parts, parts_of_alert};
pub use pattern::{is_pattern_read, pattern_groups};
pub use position::{MOST_POSITIONS, TooMany, position};
pub use printed::{Layout, format_number};
pub use provenance::{Origin, provenance};
pub use quiet::comes_apart;
pub use read::{DEEPEST, Misread, Why, read_text};
pub use reads::{decides, lineage, reads};
pub use remains::{bin, modulo};
pub use schedule::Trace;
pub use shape::Problem;
pub use sized::{Bits, absolute, bits, ceil, floor, power, round};
pub use source::Event;
pub use stand::{same_key, stand};
pub use sums::list_sum;
pub use tested::{Testing, test};
pub use unicode::category;
pub use value::Value;
pub use walk::{Found, all_parts};
pub use worded::{Cut, Tokenizer, all_words};
pub use wording::{
    change_case, join_texts, position_in_text, replace_text, reverse, split_text, substring,
    text_length, trim, truncate,
};
pub use words::Worded;
pub use zone::{Clocks, clock_of};

// The words that the options of a module take, and what a predicate gives: the
// formal definition's own types.
pub use opentide_semantics::part::Role;
pub use opentide_semantics::text::Asks;
pub use opentide_semantics::truth::Truth;
/// The types a value is cast to; [`Kind`] is what a JSON value is.
pub use opentide_semantics::words::Kind as Type;
pub use opentide_semantics::words::{
    Algorithm, As, BoxRows, Case, Charset, Clash, Clock, DateCount, DatePart, DateUnit, Depends,
    Dialect, Dir, DropKeep, Edge, Edges, Elements, Fraction, Grammar, Half, JoinKind, KeepTies,
    ListKey, Maps, Method, MissingKey, Negative, NoMatch, OfOne, OnEmpty, OnFail, OnFailure,
    OnUrlFail, Over, PastApply, PastCap, PastGroups, PastKeep, PastLength, PickKind, Place, Plus,
    Quantor, Quotient, Repeats, Span, StepTies, TextSide, TextUnit, TriggerOp, Unit, Whole,
    Wildcards, WordPart,
};
