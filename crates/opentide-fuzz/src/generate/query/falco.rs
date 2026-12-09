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
use crate::choose;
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
        choose!(self.d;
            5 => self.comparison(),
            2 => self.membership(),
            2 => self.reference(),
            1 => self.exists(),
            else 1 => self.event_type(),
        )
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
            // An argument is optional: the bare name is the coin's second face.
            ArgRule::Allowed => choose!(self.d;
                1 => self.argument(name),
                else 1 => name,
            ),
            ArgRule::Required => self.argument(name),
        };
        (written, kind)
    }

    /// `name` with its argument: the name of `evt.arg`, or an index or a word
    /// in brackets.
    fn argument(&mut self, name: String) -> String {
        if name == "evt.arg" {
            return format!("evt.arg.{}", self.word());
        }
        choose!(self.d;
            1 => format!("{name}[{}]", self.word()),
            else 1 => format!("{name}[{}]", self.d.below(5)),
        )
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
            .map(|_| {
                choose!(self.d;
                    1 => self.field().0,
                    1 => format!("\"{}\"", self.word()),
                    else 1 => self.d.below(100).to_string(),
                )
            })
            .collect();
        let list = format!("({})", items.join(", "));
        choose!(self.d;
            1 => format!("join(\",\", {list})"),
            1 => format!("concat({})", items.join(", ")).replace("concat()", "concat(proc.name)"),
            1 => format!("getopt({}, \"nt:\")[t]", self.field().0),
            else 1 => "len(())".to_owned(),
        )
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
        choose!(self.d;
            6 => word,
            3 => format!("\"{word}\""),
            2 => format!("'{word}'"),
            1 => format!("/{word}/bin"),
            1 => format!("\"{word} \\\"{word}\\\"\""),
            1 => format!("\"{}\"", "\u{e9}\u{1F600}"),
            else 1 => "\"\"".to_owned(),
        )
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
            // One type: `=` when the coin lands true, the second face.
            [one] => choose!(self.d;
                1 => format!("evt.type in ({one})"),
                else 1 => format!("evt.type = {one}"),
            ),
            _ => format!("evt.type in ({})", items.join(", ")),
        }
    }
}

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;

    use super::super::tests::buffers;
    use super::{Depth, Draw, FLAW_PERCENT, Falco, Flaws, bare, names};

    /// An event type condition: `evt.type = open` or, with one type or
    /// several, `evt.type in (open, ...)`; both of the one-type forms are
    /// written.

    /// Every name the catalogue holds today is bare, so no census draw tells the
    /// filter from `true`: it is held here, on the names it must keep out.
    #[test]
    fn a_bare_name_is_letters_digits_and_three_marks_not_led_by_a_digit() {
        for name in [
            "spawned_process",
            "proc.name",
            "k8s-pod",
            "a1",
            "_x",
            "-x",
            ".",
        ] {
            assert!(bare(name), "{name}");
        }
        for name in ["", "1st", "9", "a b", "a(b)", "evt.arg[0]", "é", "a\"b"] {
            assert!(!bare(name), "{name}");
        }
    }
    #[test]
    fn one_event_type_is_written_with_an_equals_sign_and_with_in() {
        let texts: Vec<String> = buffers(500, 0x2772_0000_0002)
            .iter()
            .map(|bytes| {
                let mut u = Unstructured::new(bytes);
                let mut draw = Draw::new(&mut u);
                let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
                Falco {
                    d: draw,
                    depth: Depth::new(3),
                    flaws,
                    cat: names(),
                }
                .event_type()
            })
            .collect();
        assert!(
            texts
                .iter()
                .all(|text| text.starts_with("evt.type = ") || text.starts_with("evt.type in (")),
            "{texts:?}"
        );
        let equals = texts
            .iter()
            .filter(|text| text.starts_with("evt.type = "))
            .count();
        assert!(equals > 50, "{equals} of {}", texts.len());
        let single_in = texts
            .iter()
            .filter(|text| text.starts_with("evt.type in (") && !text.contains(','))
            .count();
        assert!(single_in > 50, "{single_in} of {}", texts.len());
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("falco.rs"),
            0x815e_3b1f_d1a9_a67f,
            |written| {
                for bytes in buffers(3_000, 0x2772_0000_0001) {
                    written.add(&super::query(&mut Unstructured::new(&bytes)));
                }
            },
        );
    }
}
