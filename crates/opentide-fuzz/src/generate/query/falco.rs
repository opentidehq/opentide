//! Falco conditions (#2772): the language of a rule's `condition`, drawn from the
//! catalog the engine compiles in: fields (with their arguments and
//! transformers), the default rules' macros and lists, event types, and the
//! operators.
//!
//! A condition is a disjunction of conjunctions of possibly negated terms, a term
//! being a macro's name, a comparison (`proc.name = bash`, `fd.sport > 1024`,
//! `fd.name startswith "/etc"`), a membership (`evt.type in (open, openat)`,
//! `proc.name in shell_binaries`) or `field exists`. About one condition in ten has
//! a [`Flaw`]: a comparison with no right-hand side, a field no source has, an empty
//! list. A field's type is not checked by the parser, so most of those that have a
//! wrong field still parse.

use std::sync::OnceLock;

use arbitrary::Unstructured;
use opentide_falco::catalog::{ArgRule, Catalog, Kind};

use super::combine::{Depth, Flaw, Flaws, length, weighted};
use crate::generate::Draw;

/// How many conditions in a hundred have a flaw.
const FLAW_PERCENT: u8 = 10;

/// What the generator reads of the catalog, once.
struct Names {
    /// The fields of the syscall source that are not deprecated: name, kind,
    /// and how an argument is written.
    fields: Vec<(String, Kind, ArgRule)>,
    macros: Vec<String>,
    lists: Vec<String>,
    events: Vec<String>,
}

/// A name a condition can hold bare: letters, digits, `_`, `.`, `-`.
fn bare(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))
        && !name.starts_with(|c: char| c.is_ascii_digit())
}

fn names() -> &'static Names {
    static NAMES: OnceLock<Names> = OnceLock::new();
    NAMES.get_or_init(|| {
        let catalog = Catalog::cached();
        let fields = catalog
            .fields
            .iter()
            .filter(|f| f.applies_to("syscall") && !f.deprecated && !f.print_only)
            .map(|f| (f.name.clone(), f.kind, f.arg))
            .collect();
        let macros = catalog.macros.keys().filter(|n| bare(n)).cloned().collect();
        let lists = catalog.lists.keys().filter(|n| bare(n)).cloned().collect();
        let events = catalog
            .events()
            .filter(|n| bare(n))
            .map(str::to_owned)
            .collect();
        Names {
            fields,
            macros,
            lists,
            events,
        }
    })
}

/// A condition drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    Falco {
        d: draw,
        depth: Depth::new(3),
        flaws,
        cat: names(),
    }
    .condition()
}

struct Falco<'u, 'a> {
    d: Draw<'u, 'a>,
    depth: Depth,
    flaws: Flaws,
    cat: &'static Names,
}

/// Comparison operators, and the kinds of field each is for.
const OPERATORS: &[(u32, &str)] = &[
    (8, "="),
    (4, "!="),
    (2, "<"),
    (1, "<="),
    (2, ">"),
    (1, ">="),
    (4, "contains"),
    (2, "icontains"),
    (3, "startswith"),
    (2, "endswith"),
    (1, "glob"),
    (1, "iglob"),
    (1, "bcontains"),
];

/// Transformers of a field, with how many arguments each takes besides it.
const TRANSFORMERS: &[&str] = &["tolower", "toupper", "b64", "basename", "len"];

impl Falco<'_, '_> {
    fn condition(&mut self) -> String {
        let mut out = self.or();
        // A flaw nothing took a place for: the condition is left plain.
        if self.flaws.take(Flaw::EmptyList) {
            out.push_str(" and proc.name in ()");
        }
        out
    }

    fn or(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(6, 1usize), (3, 2), (1, 3)]);
        let parts: Vec<String> = (0..count).map(|_| self.and()).collect();
        parts.join(" or ")
    }

    fn and(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(3, 1usize), (4, 2), (3, 3), (1, 5)]);
        let parts: Vec<String> = (0..count).map(|_| self.negatable()).collect();
        parts.join(" and ")
    }

    fn negatable(&mut self) -> String {
        let term = self.term();
        if self.d.chance(1, 5) {
            format!("not {term}")
        } else {
            term
        }
    }

    fn term(&mut self) -> String {
        if self.depth.left() > 0 && self.d.chance(1, 8) {
            let mut inner = String::new();
            if self.depth.enter() {
                inner = self.or();
                self.depth.leave();
            }
            return format!("({inner})");
        }
        match *weighted(&mut self.d, &[(5, 0), (2, 1), (2, 2), (1, 3), (1, 4)]) {
            0 => self.comparison(),
            1 => self.membership(),
            2 => self.reference(),
            3 => self.exists(),
            _ => self.event_type(),
        }
    }

    fn word(&mut self) -> String {
        self.d.word().to_owned()
    }

    fn field(&mut self) -> (String, Kind) {
        if self.flaws.take(Flaw::UnknownName) {
            return (format!("proc.no_such_{}", self.word()), Kind::String);
        }
        let at = self.d.below(self.cat.fields.len());
        let Some((name, kind, arg)) = self.cat.fields.get(at).cloned() else {
            return ("proc.name".to_owned(), Kind::String);
        };
        let written = match arg {
            ArgRule::None => name,
            ArgRule::Allowed if self.d.flip() => name,
            _ if name == "evt.arg" => format!("evt.arg.{}", self.word()),
            _ if self.d.flip() => format!("{name}[{}]", self.d.below(5)),
            _ => format!("{name}[{}]", self.word()),
        };
        (written, kind)
    }

    /// A field, perhaps behind a transformer.
    fn lhs(&mut self) -> (String, Kind) {
        if self.d.chance(1, 14) {
            return (self.transformer_list(), Kind::String);
        }
        let (field, kind) = self.field();
        if self.d.chance(1, 8) && !field.contains('[') {
            let transformer = *self.d.pick_ref(TRANSFORMERS);
            return (format!("{transformer}({field})"), Kind::String);
        }
        (field, kind)
    }

    /// A transformer that takes a list: `join`, `concat`, `getopt`, `len(())`.
    fn transformer_list(&mut self) -> String {
        let count = length(&mut self.d, 0, 3);
        let items: Vec<String> = (0..count)
            .map(|_| match self.d.below(3) {
                0 => self.field().0,
                1 => format!("\"{}\"", self.word()),
                _ => self.d.below(100).to_string(),
            })
            .collect();
        let list = format!("({})", items.join(", "));
        match self.d.below(4) {
            0 => format!("join(\",\", {list})"),
            1 => format!("concat({})", items.join(", ")).replace("concat()", "concat(proc.name)"),
            2 => format!("getopt({}, \"nt:\")[t]", self.field().0),
            _ => "len(())".to_owned(),
        }
    }

    fn value(&mut self, kind: Kind) -> String {
        match kind {
            Kind::Number => self.d.below(70_000).to_string(),
            Kind::Bool => (*self.d.pick_ref(&["true", "false", "0", "1"])).to_owned(),
            Kind::Ip => format!(
                "{}.{}.{}.{}",
                self.d.below(256),
                self.d.below(256),
                self.d.below(256),
                self.d.below(256)
            ),
            _ => self.string(),
        }
    }

    fn string(&mut self) -> String {
        let word = self.word();
        match *weighted(
            &mut self.d,
            &[(6, 0), (3, 1), (2, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
        ) {
            0 => word,
            1 => format!("\"{word}\""),
            2 => format!("'{word}'"),
            3 => format!("/{word}/bin"),
            4 => format!("\"{word} \\\"{word}\\\"\""),
            5 => format!("\"{}\"", "\u{e9}\u{1F600}"),
            _ => "\"\"".to_owned(),
        }
    }

    fn list(&mut self, kind: Kind) -> String {
        if self.flaws.take(Flaw::EmptyList) {
            return "()".to_owned();
        }
        let count = length(&mut self.d, 1, 5);
        let items: Vec<String> = (0..count).map(|_| self.value(kind)).collect();
        format!("({})", items.join(", "))
    }

    fn comparison(&mut self) -> String {
        let (lhs, kind) = self.lhs();
        let ordering = matches!(kind, Kind::Number | Kind::Ip) && self.d.chance(2, 3);
        let operator = if ordering {
            *self.d.pick_ref(&["=", "!=", "<", ">", "<=", ">="])
        } else {
            *weighted(&mut self.d, OPERATORS)
        };
        if self.flaws.take(Flaw::MissingArgument) {
            return format!("{lhs} {operator}");
        }
        // An ordering takes a number, whatever the field holds.
        if matches!(operator, "<" | "<=" | ">" | ">=") {
            return format!("{lhs} {operator} {}", self.d.below(70_000));
        }
        // A modifier before a list: any, all or one of its items.
        if matches!(operator, "=" | "!=") && self.d.chance(1, 12) {
            let modifier = *self.d.pick_ref(&["anyof", "allof", "oneof"]);
            let list = self.list(kind);
            return format!("{lhs} {operator} {modifier} {list}");
        }
        if self.d.chance(1, 10) {
            let (rhs, _) = self.field();
            return format!("{lhs} {operator} val({rhs})");
        }
        let rhs = self.value(kind);
        format!("{lhs} {operator} {rhs}")
    }

    fn membership(&mut self) -> String {
        let (lhs, kind) = self.lhs();
        let operator = *weighted(&mut self.d, &[(6, "in"), (1, "intersects"), (1, "pmatch")]);
        if !self.cat.lists.is_empty() && self.d.chance(1, 3) {
            let at = self.d.below(self.cat.lists.len());
            let name = self.cat.lists.get(at).cloned().unwrap_or_default();
            return format!("{lhs} {operator} {name}");
        }
        let list = self.list(kind);
        format!("{lhs} {operator} {list}")
    }

    fn reference(&mut self) -> String {
        if self.cat.macros.is_empty() {
            return "container".to_owned();
        }
        let at = self.d.below(self.cat.macros.len());
        self.cat.macros.get(at).cloned().unwrap_or_default()
    }

    fn exists(&mut self) -> String {
        let (field, _) = self.field();
        format!("{field} exists")
    }

    fn event_type(&mut self) -> String {
        let count = length(&mut self.d, 1, 4);
        let items: Vec<String> = (0..count)
            .map(|_| {
                let at = self.d.below(self.cat.events.len().max(1));
                self.cat
                    .events
                    .get(at)
                    .cloned()
                    .unwrap_or_else(|| "open".to_owned())
            })
            .collect();
        match items.as_slice() {
            [one] if self.d.flip() => format!("evt.type = {one}"),
            _ => format!("evt.type in ({})", items.join(", ")),
        }
    }
}
