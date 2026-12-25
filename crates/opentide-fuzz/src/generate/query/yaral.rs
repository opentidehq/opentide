//! YARA-L 2.0 (#2773): a rule, or a search, drawn from the UDM and the function
//! catalogue the engine compiles in.
//!
//! A **rule** has a `meta` section and an `events` section of statements on one or
//! two event variables (each filtered on `metadata.event_type`, with comparisons
//! on fields the UDM has and values their types take: an enumerated field its
//! values), placeholders, a `match` section with a hop, tumbling or sliding window,
//! an `outcome` section (aggregations, `if`, `window_start`), a `condition` section
//! (an event, a count, `and`, `any of [..]`), and then `options`, `setup` and
//! `export`. A **search** has bare fields, stages, `match`, `outcome`, `dedup`,
//! `order`, `limit`, `select`, `unselect`, `cross join`, `left join` and `right join`.
//!
//! About one text in ten has a [`Flaw`] (a field or a function the catalogue does not
//! have, a call with no arguments, an empty array), and one in thirty is cut short
//! at a character, so that the parser's recovery has input too.

use std::sync::OnceLock;

use arbitrary::Unstructured;
use opentide_yaral::catalog::{Functions, TypeKind, Udm};

use super::combine::{Depth, Flaw, Flaws, length};
use crate::generate::Draw;
use crate::{choose, dispatch};

/// How many texts in a hundred have a flaw.
const FLAW_PERCENT: u8 = 10;

/// What a UDM field holds, as far as a comparison goes.
#[derive(Debug, Clone)]
enum Ty {
    Str,
    Int,
    Float,
    Bool,
    /// An enumerated type's values.
    Enum(Vec<String>),
}

/// A field reached from the event root: its path, its type, whether it repeats.
#[derive(Debug, Clone)]
struct Leaf {
    path: String,
    ty: Ty,
    repeated: bool,
}

/// What the generator reads of the function catalogue, once.
struct Catalog {
    /// Functions that take strings and answer a boolean: predicates.
    predicates: Vec<(String, usize, usize)>,
    /// Functions of one string that answer a string.
    transforms: Vec<(String, usize, usize)>,
    /// Aggregations a rule has: `count`, `sum`, `array`, ...
    aggregations: Vec<String>,
    /// Aggregations only a search has: `avg`, `earliest`, ...
    search_aggregations: Vec<String>,
    /// The `metrics.*` functions.
    metrics: Vec<String>,
}

/// The arguments the generator writes to a function that takes `min` to `max`
/// (`None`: any number more): from `min` to `max`, one more than `min` when
/// open-ended, and never more than 3.
fn arity(min: usize, max: Option<usize>) -> (usize, usize) {
    (min, max.unwrap_or(min + 1).min(3))
}

fn catalog() -> &'static Catalog {
    static CATALOG: OnceLock<Catalog> = OnceLock::new();
    CATALOG.get_or_init(|| {
        let functions = Functions::cached();
        let mut out = Catalog {
            predicates: Vec::new(),
            transforms: Vec::new(),
            aggregations: Vec::new(),
            search_aggregations: Vec::new(),
            metrics: Vec::new(),
        };
        for f in functions.all() {
            let rules = f.availability.iter().any(|a| a == "rules");
            let search = f.availability.iter().any(|a| a == "search");
            if f.aggregation {
                if rules {
                    out.aggregations.push(f.name.clone());
                } else if search {
                    out.search_aggregations.push(f.name.clone());
                }
                continue;
            }
            if f.namespace.as_deref() == Some("metrics") {
                if rules {
                    out.metrics.push(f.name.clone());
                }
                continue;
            }
            if !(rules && search) {
                continue;
            }
            let strings = !f.params.is_empty() && f.params.iter().all(|p| p == "STRING");
            let arity = arity(f.min_args, f.max_args);
            match f.result.as_deref() {
                Some("BOOL") if strings => out.predicates.push((f.name.clone(), arity.0, arity.1)),
                Some("STRING") if strings && f.min_args == 1 && f.max_args == Some(1) => {
                    out.transforms.push((f.name.clone(), 1, 1));
                }
                _ => {}
            }
        }
        out
    })
}

/// A text drawn from `u`: a rule three times in four, a search otherwise.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    let cut = draw.chance(1, 30);
    let search = draw.chance(1, 4);
    let mut generator = Gen {
        d: draw,
        flaws,
        depth: Depth::new(2),
        udm: Udm::cached(),
        events: Vec::new(),
        placeholders: Vec::new(),
        outcomes: Vec::new(),
        windowed: false,
        lists: 0,
    };
    let mut text = if search {
        generator.search()
    } else {
        generator.rule()
    };
    if cut && !text.is_empty() {
        let at = generator.d.below(text.len());
        let at = (0..=at)
            .rev()
            .find(|i| text.is_char_boundary(*i))
            .unwrap_or(0);
        text.truncate(at);
    }
    text
}

struct Gen<'u, 'a> {
    d: Draw<'u, 'a>,
    flaws: Flaws,
    depth: Depth,
    udm: &'static Udm,
    /// The event variables of the text, without `$`.
    events: Vec<String>,
    /// The placeholders `events` bound to a field, without `$`.
    placeholders: Vec<String>,
    /// The outcome variables.
    outcomes: Vec<String>,
    /// Whether the text has a `match` window.
    windowed: bool,
    /// How many `in` statements the text has so far.
    lists: usize,
}

/// Names for variables.
const VARIABLES: &[&str] = &["e", "login", "proc", "net", "t", "ev", "target", "x1"];

/// The words a string value is made of.
const VALUES: &[&str] = &[
    "alice",
    "web01.example.com",
    "powershell.exe",
    "C:\\\\Windows\\\\System32\\\\cmd.exe",
    "say \\\"hi\\\"",
    "tab\\there",
    "line\\nbreak",
    "10.0.0.1",
    "",
    " ",
    "caf\u{e9}",
    "\u{65e5}\u{672c}",
    "\u{1F600}",
    "a=b&c=d",
    "$e.not.a.field",
    "/not/a/regex/",
    "100%",
];

/// Regexes (RE2), with edge forms: an anchor, an escaped slash, a class, a count.
const REGEXES: &[&str] = &[
    "\\\\powershell\\.exe$",
    "^[a-z]+\\d{2,4}$",
    "(?i)cmd\\.exe",
    "a{2,3}b+",
    "[^\\/]+\\/[^\\/]+",
    "\\bword\\b",
    "(foo|bar)baz",
    ".*suspicious.*",
    "\\x41\\x42",
    "[[:alpha:]]+",
    "\\\\\\\\host\\\\share",
    "\u{e9}\u{e8}",
];

/// Meta keys (none is a keyword).
const META_KEYS: &[&str] = &[
    "author",
    "description",
    "severity",
    "priority",
    "reference",
    "version",
    "mitre_attack_tactic",
    "rule_name",
    "type",
];

/// Reference lists and data tables a tenant may have.
const LISTS: &[&str] = &["corp_ranges", "bad_hosts", "admins", "servers", "tor_nodes"];

impl Gen<'_, '_> {
    // ----------------------------------------------------------------- fields

    /// A field of the event, walked from the root: `want` filters its type.
    fn leaf(&mut self, want: fn(&Ty) -> bool) -> Leaf {
        for _ in 0..40 {
            let mut message = self.udm.message(&self.udm.roots.event);
            let mut path: Vec<String> = Vec::new();
            let mut repeated = false;
            for _ in 0..6 {
                let Some(current) = message else { break };
                let fields: Vec<_> = current
                    .fields
                    .iter()
                    .filter(|f| !f.deprecated && !f.name.is_empty())
                    .collect();
                if fields.is_empty() {
                    break;
                }
                let field = *self.d.pick_ref(&fields);
                path.push(field.name.clone());
                repeated |= field.repeated;
                match self.udm.kind_of(field) {
                    TypeKind::Message(next) => message = Some(next),
                    TypeKind::Enum(_, values) => {
                        let ty = Ty::Enum(values.to_vec());
                        if want(&ty) && !values.is_empty() {
                            return Leaf {
                                path: path.join("."),
                                ty,
                                repeated,
                            };
                        }
                        break;
                    }
                    TypeKind::Scalar(name) => {
                        let ty = match name {
                            "string" => Ty::Str,
                            "bool" => Ty::Bool,
                            "double" | "float" => Ty::Float,
                            "bytes" => break,
                            _ => Ty::Int,
                        };
                        if want(&ty) {
                            return Leaf {
                                path: path.join("."),
                                ty,
                                repeated,
                            };
                        }
                        break;
                    }
                    TypeKind::Free => break,
                }
            }
        }
        Leaf {
            path: "principal.hostname".to_owned(),
            ty: Ty::Str,
            repeated: false,
        }
    }

    fn is_str(ty: &Ty) -> bool {
        matches!(ty, Ty::Str)
    }

    fn is_int(ty: &Ty) -> bool {
        matches!(ty, Ty::Int)
    }

    /// A field as written: `$e.principal.hostname`, or bare in a search.
    fn at(&self, event: Option<&str>, leaf: &Leaf) -> String {
        match event {
            Some(var) => format!("${var}.{}", leaf.path),
            None => leaf.path.clone(),
        }
    }

    // ----------------------------------------------------------------- values

    fn string_value(&mut self) -> String {
        let body = (*self.d.pick_ref(VALUES)).to_owned();
        format!("\"{body}\"")
    }

    /// A regex literal: `/re/`.
    fn regex(&mut self) -> String {
        format!("/{}/", self.d.pick_ref(REGEXES))
    }

    /// A raw string: back-quoted, with no escapes in it.
    fn raw_string(&mut self) -> String {
        format!(
            "`{}`",
            self.d
                .pick_ref(&["login\\.php", "C:\\Windows\\x41", "a\"b", "\\d+"])
        )
    }

    fn function_name(&mut self) -> String {
        if self.flaws.take(Flaw::UnknownName) {
            return format!("strings.no_such_{}", self.d.below(100));
        }
        let c = catalog();
        let (name, _, _) = self.d.pick_ref(&c.transforms).clone();
        name
    }

    // ------------------------------------------------------------- statements

    /// A statement on `event` (`None` in a search): a comparison, a predicate, a
    /// membership, an `or` in parentheses, a negation.
    fn statement(&mut self, event: Option<&str>) -> String {
        choose!(self.d;
            8 => self.string_comparison(event),
            3 => self.number_comparison(event),
            3 => self.predicate(event),
            2 => self.membership(event),
            3 => self.either(event),
            2 => self.negation(event),
            2 => self.quantified(event),
            2 => self.regex_comparison(event),
            2 => self.indexed(event),
            1 => self.arithmetic(event),
            else 1 => self.transformed(event),
        )
    }

    fn string_comparison(&mut self, event: Option<&str>) -> String {
        let mut leaf = self.leaf(|_| true);
        if self.flaws.take(Flaw::UnknownName) {
            leaf.path = format!("{}.no_such_field_{}", leaf.path, self.d.below(100));
        }
        let field = self.at(event, &leaf);
        match &leaf.ty {
            Ty::Enum(values) => {
                let value = self.d.pick_ref(values).clone();
                let op = if self.d.chance(1, 5) { "!=" } else { "=" };
                format!("{field} {op} \"{value}\"")
            }
            Ty::Str => {
                let op = *self.d.pick_ref(&["=", "=", "!="]);
                let value = if self.d.chance(1, 6) {
                    self.raw_string()
                } else {
                    self.string_value()
                };
                let nocase = if self.d.chance(1, 4) { " nocase" } else { "" };
                format!("{field} {op} {value}{nocase}")
            }
            Ty::Bool => format!("{field} = {}", self.d.pick_ref(&["true", "false"])),
            Ty::Int | Ty::Float => {
                let op = *self.d.pick_ref(&["=", "!=", "<", "<=", ">", ">="]);
                format!("{field} {op} {}", self.number())
            }
        }
    }

    fn number(&mut self) -> String {
        choose!(self.d;
            1 => format!("{}.{}", self.d.below(100), self.d.below(100)),
            1 => "0".to_owned(),
            else 3 => self.d.below(70_000).to_string(),
        )
    }

    fn number_comparison(&mut self, event: Option<&str>) -> String {
        let leaf = self.leaf(Self::is_int);
        let field = self.at(event, &leaf);
        let op = *self.d.pick_ref(&["=", "!=", "<", "<=", ">", ">="]);
        format!("{field} {op} {}", self.d.below(70_000))
    }

    /// `re.regex($e.f, /x/) nocase`, `strings.contains($e.f, "x")`,
    /// `net.ip_in_range_cidr(...)`.
    fn predicate(&mut self, event: Option<&str>) -> String {
        let c = catalog();
        let (name, min, max) = self.d.pick_ref(&c.predicates).clone();
        let leaf = self.leaf(Self::is_str);
        let field = self.at(event, &leaf);
        let count = if self.flaws.take(Flaw::MissingArgument) {
            0
        } else {
            self.argument_count(min, max)
        };
        let mut arguments = Vec::new();
        for at in 0..count {
            arguments.push(if at == 0 {
                field.clone()
            } else {
                self.predicate_argument(&name)
            });
        }
        let nocase = if name == "re.regex" && self.d.chance(1, 3) {
            " nocase"
        } else {
            ""
        };
        format!("{name}({}){nocase}", arguments.join(", "))
    }

    /// How many arguments a call of `min` to `max` gets: each count in that range.
    fn argument_count(&mut self, min: usize, max: usize) -> usize {
        min + self.d.below(max.saturating_sub(min) + 1)
    }

    /// An argument after the field of the predicate `name`: a pattern for
    /// `re.regex`, a range for `net.ip_in_range_cidr`, a string for the rest.
    fn predicate_argument(&mut self, name: &str) -> String {
        dispatch!(name;
            "re.regex" => self.regex_argument(),
            "net.ip_in_range_cidr" => "\"10.0.0.0/8\"".to_owned(),
            else => self.string_value(),
        )
    }

    /// The pattern of `re.regex`: a regex literal or a raw string.
    fn regex_argument(&mut self) -> String {
        if self.d.flip() {
            self.regex()
        } else {
            self.raw_string()
        }
    }

    /// `$e.f in %list`, `in regex %list`, `in cidr %list`, `in %table.column`.
    fn membership(&mut self, event: Option<&str>) -> String {
        if self.lists >= 3 {
            return self.string_comparison(event);
        }
        self.lists += 1;
        let leaf = self.leaf(Self::is_str);
        let field = self.at(event, &leaf);
        let list = *self.d.pick_ref(LISTS);
        choose!(self.d;
            1 => format!("{field} in %{list}"),
            1 => format!("{field} in regex %{list}{}", self.nocase()),
            1 => format!("{field} in cidr %{list}"),
            1 => format!("{field} in %{list}.{}", self.d.word()),
            else 1 => format!("{field} in %{list}{}", self.nocase()),
        )
    }

    fn nocase(&mut self) -> &'static str {
        if self.d.chance(1, 3) { " nocase" } else { "" }
    }

    /// `( a or b )`: two statements in parentheses.
    fn either(&mut self, event: Option<&str>) -> String {
        if !self.depth.enter() {
            return self.string_comparison(event);
        }
        let a = self.statement(event);
        let b = self.statement(event);
        self.depth.leave();
        format!("({a} or {b})")
    }

    fn negation(&mut self, event: Option<&str>) -> String {
        let leaf = self.leaf(Self::is_str);
        let field = self.at(event, &leaf);
        format!("not {field} = {}", self.string_value())
    }

    /// `any $e.f = "x"`, `all $e.f != "x"`, on a repeated field.
    fn quantified(&mut self, event: Option<&str>) -> String {
        for _ in 0..20 {
            let leaf = self.leaf(Self::is_str);
            if leaf.repeated {
                let field = self.at(event, &leaf);
                let (quantifier, op) =
                    *self
                        .d
                        .pick_ref(&[("any", "="), ("all", "!="), ("any", "!=")]);
                return format!("{quantifier} {field} {op} {}", self.string_value());
            }
        }
        self.string_comparison(event)
    }

    fn regex_comparison(&mut self, event: Option<&str>) -> String {
        let leaf = self.leaf(Self::is_str);
        let field = self.at(event, &leaf);
        format!("{field} = {}{}", self.regex(), self.nocase())
    }

    /// `$e.additional.fields["k"] = "v"`, `$e.f[0] = "v"`.
    fn indexed(&mut self, event: Option<&str>) -> String {
        for _ in 0..20 {
            let leaf = self.leaf(Self::is_str);
            if leaf.repeated {
                let field = self.at(event, &leaf);
                return format!("{field}[{}] = {}", self.d.below(3), self.string_value());
            }
        }
        let field = match event {
            Some(var) => format!("${var}.additional.fields"),
            None => "additional.fields".to_owned(),
        };
        let key = *self
            .d
            .pick_ref(&["Owner", "k", "caf\u{e9}", "a b", "q\\\"uote"]);
        format!("{field}[\"{key}\"] = {}", self.string_value())
    }

    /// `$e.sent + $e.received > 1000 * 1024 / 2`.
    fn arithmetic(&mut self, event: Option<&str>) -> String {
        let a = self.leaf(Self::is_int);
        let b = self.leaf(Self::is_int);
        let (a, b) = (self.at(event, &a), self.at(event, &b));
        let op = *self.d.pick_ref(&["+", "-", "*"]);
        format!(
            "{a} {op} {b} > {} * {} / {}",
            1 + self.d.below(100),
            1 + self.d.below(1024),
            1 + self.d.below(9)
        )
    }

    /// `strings.to_lower($e.f) = "x"`.
    fn transformed(&mut self, event: Option<&str>) -> String {
        let name = self.function_name();
        let leaf = self.leaf(Self::is_str);
        let field = self.at(event, &leaf);
        let arguments = if self.flaws.take(Flaw::MissingArgument) {
            String::new()
        } else {
            field
        };
        format!("{name}({arguments}) = {}", self.string_value())
    }

    // ------------------------------------------------------------------ rules

    fn event_var(&mut self) -> String {
        let name = format!(
            "{}{}",
            self.d.pick_ref(VARIABLES),
            if self.events.is_empty() { "" } else { "2" }
        );
        self.events.push(name.clone());
        name
    }

    /// The events of one variable: its type filter, then 0 to 3 statements.
    fn event_statements(&mut self, var: &str, out: &mut String) {
        let ty = self.event_type_leaf();
        let Ty::Enum(values) = &ty.ty else {
            return;
        };
        let value = self.d.pick_ref(values).clone();
        out.push_str(&format!("    ${var}.{} = \"{value}\"\n", ty.path));
        for _ in 0..length(&mut self.d, 0, 3) {
            let statement = self.statement(Some(var));
            out.push_str(&format!("    {statement}\n"));
        }
    }

    /// `metadata.event_type`, with its values.
    fn event_type_leaf(&mut self) -> Leaf {
        let values = self
            .udm
            .message(&self.udm.roots.event)
            .and_then(|root| root.fields.iter().find(|f| f.name == "metadata"))
            .and_then(|f| match self.udm.kind_of(f) {
                TypeKind::Message(m) => m.fields.iter().find(|f| f.name == "event_type"),
                _ => None,
            })
            .and_then(|f| match self.udm.kind_of(f) {
                TypeKind::Enum(_, values) => Some(values.to_vec()),
                _ => None,
            })
            .unwrap_or_else(|| vec!["USER_LOGIN".to_owned()]);
        Leaf {
            path: "metadata.event_type".to_owned(),
            ty: Ty::Enum(values),
            repeated: false,
        }
    }

    fn rule(&mut self) -> String {
        let mut out = String::new();
        if self.d.chance(1, 6) {
            out.push_str(&format!("// {}\n", self.d.word()));
        }
        out.push_str(&format!(
            "rule {}_{} {{\n",
            self.d.word(),
            self.d.below(1000)
        ));
        // meta
        out.push_str(&self.meta());
        if self.d.chance(1, 12) {
            return self.graph_rule(out);
        }
        // events
        let two = self.d.chance(1, 3);
        let first = self.event_var();
        out.push_str("  events:\n");
        self.event_statements(&first, &mut out);
        let mut second = None;
        let mut join = None;
        if two {
            let var = self.event_var();
            self.event_statements(&var, &mut out);
            // Joined on a placeholder: both events bind it.
            let a = self.leaf(Self::is_str);
            let name = self.placeholder();
            out.push_str(&format!("    ${name} = ${first}.{}\n", a.path));
            out.push_str(&format!("    ${var}.{} = ${name}\n", a.path));
            join = Some(name);
            second = Some(var);
        } else if self.d.chance(1, 2) {
            let a = self.leaf(Self::is_str);
            let name = self.placeholder();
            out.push_str(&format!("    ${name} = ${first}.{}\n", a.path));
            join = Some(name);
        }
        // match
        if let Some(name) = &join
            && (second.is_some() || self.d.chance(2, 3))
        {
            out.push_str(&self.rule_match(name, &first, second.is_some()));
        }
        // outcome
        let outcome = self.d.chance(2, 3);
        if outcome {
            out.push_str(&self.outcome(&first, join.as_deref()));
        }
        // condition
        out.push_str(&self.condition(&first, second.as_deref()));
        // options
        if self.d.chance(1, 5) {
            out.push_str(&self.options());
        }
        // export
        if outcome && self.d.chance(1, 8) && !self.outcomes.is_empty() {
            let column = self.outcomes[0].clone();
            out.push_str(&format!(
                "  export:\n    %{}.write_row({}: ${column})\n",
                self.d.pick_ref(LISTS),
                self.d.word()
            ));
        }
        out.push_str("}\n");
        out
    }

    fn placeholder(&mut self) -> String {
        let name = format!("{}{}", self.d.word(), self.placeholders.len());
        self.placeholders.push(name.clone());
        name
    }

    fn meta(&mut self) -> String {
        let mut out = String::from("  meta:\n");
        let mut keys: Vec<&str> = Vec::new();
        for _ in 0..length(&mut self.d, 1, 4) {
            let key = *self.d.pick_ref(META_KEYS);
            if keys.contains(&key) {
                continue;
            }
            keys.push(key);
            let value = self.string_value();
            out.push_str(&format!("    {key} = {value}\n"));
        }
        out
    }

    /// A rule that reads the entity graph: `setup` names the graph's entity `$g`, which
    /// `events` binds to the event's IP and `condition` reads.
    fn graph_rule(&mut self, mut head: String) -> String {
        let list = *self.d.pick_ref(LISTS);
        head.push_str(&choose!(self.d;
            1 => format!("  setup:\n    graph_override ($g.graph.entity.ip = %{list}.ip)\n"),
            1 => format!("  setup:\n    graph_append [$g, %{list}]\n"),
            else 1 => format!(
                "  setup:\n    graph_exclude ($g.graph.entity.hostname = %{list}.hostname)\n"
            ),
        ));
        let first = self.event_var();
        head.push_str("  events:\n");
        self.event_statements(&first, &mut head);
        head.push_str(&format!(
            "    $g.graph.entity.ip = $ip\n    ${first}.principal.ip = $ip\n  match:\n    $ip over {}\n",
            self.d.pick_ref(&["5m", "1h", "12h"])
        ));
        self.windowed = true;
        head.push_str(&format!("  condition:\n    ${first} and $g\n}}\n"));
        head
    }

    /// A window in a rule: hop (`over`), tumbling (`by`) or sliding (`over .. after`).
    fn rule_match(&mut self, name: &str, pivot: &str, joined: bool) -> String {
        self.windowed = true;
        let size = *self
            .d
            .pick_ref(&["5m", "10m", "30m", "1h", "2h", "12h", "1d"]);
        let window = choose!(self.d;
            1 if !joined => format!("by {}", self.d.pick_ref(&["1h", "6h", "24h", "2d"])),
            1 if joined => format!(
                "over {size} {} ${pivot}",
                self.d.pick_ref(&["after", "before"])
            ),
            else 2 => format!("over {size}"),
        );
        format!("  match:\n    ${name} {window}\n")
    }

    /// Outcome variables: aggregations of fields, a score, `if`, the window's ends.
    fn outcome(&mut self, event: &str, placeholder: Option<&str>) -> String {
        let mut out = String::from("  outcome:\n");
        let c = catalog();
        for at in 0..length(&mut self.d, 1, 4) {
            let name = format!(
                "{}{at}",
                self.d
                    .pick_ref(&["risk_score", "total", "n", "seen", "who"])
            );
            let name = if at == 0 {
                "risk_score".to_owned()
            } else {
                name
            };
            // A false guard writes a number, as the last alternative does.
            let value = choose!(self.d;
                1 => format!("max({})", self.d.below(100)),
                1 => self.aggregation_outcome(event),
                1 => self.distinct_outcome(event),
                1 => self.negative_or_text(),
                1 if self.windowed => "window_start".to_owned(),
                1 if self.windowed => "window_end".to_owned(),
                1 if !self.windowed && placeholder.is_none() => self.if_outcome(event),
                1 if self.d.chance(1, 3) => self.scaled_max_outcome(event),
                else 0 => format!("{}", self.d.below(100)),
            );
            out.push_str(&format!("    ${name} = {value}\n"));
            self.outcomes.push(name);
        }
        if self.d.chance(1, 12) {
            let metric = self.d.pick_ref(&c.metrics).clone();
            let _ = placeholder;
            out.push_str(&format!(
                "    $recent = max({metric}(period:1d, window:30d, metric:value_sum, agg:max, principal.ip_geo_artifact.location.country_or_region: *))\n"
            ));
            self.outcomes.push("recent".to_owned());
        }
        out
    }

    /// `sum($e.f)`, `array($e.f)`: an aggregation of the catalogue over a number
    /// or, for the ones that take anything, a string.
    fn aggregation_outcome(&mut self, event: &str) -> String {
        let aggregation = self.d.pick_ref(&catalog().aggregations).clone();
        let leaf = self.leaf(Self::is_int);
        // `sum` and its kind take numbers, `count`, `array` anything.
        let number = matches!(aggregation.as_str(), "sum" | "max" | "min");
        let leaf = if number {
            leaf
        } else {
            self.leaf(Self::is_str)
        };
        format!("{aggregation}(${event}.{})", leaf.path)
    }

    /// `count_distinct($e.f)`.
    fn distinct_outcome(&mut self, event: &str) -> String {
        let leaf = self.leaf(Self::is_str);
        format!("count_distinct(${event}.{})", leaf.path)
    }

    /// A negative number one time in four, a quoted word otherwise.
    fn negative_or_text(&mut self) -> String {
        if self.d.chance(1, 4) {
            format!("-{}", 1 + self.d.below(100))
        } else {
            format!("\"{}\"", self.d.word())
        }
    }

    /// `if($e.f = "x", 1, 2)`.
    fn if_outcome(&mut self, event: &str) -> String {
        let leaf = self.leaf(Self::is_str);
        format!(
            "if(${event}.{} = {}, {}, {})",
            leaf.path,
            self.string_value(),
            self.d.below(100),
            self.d.below(100)
        )
    }

    /// `max($e.f) / 3`.
    fn scaled_max_outcome(&mut self, event: &str) -> String {
        let leaf = self.leaf(Self::is_int);
        format!("max(${event}.{}) / {}", leaf.path, 1 + self.d.below(9))
    }

    fn condition(&mut self, first: &str, second: Option<&str>) -> String {
        let mut out = String::from("  condition:\n");
        if self.flaws.take(Flaw::EmptyList) {
            out.push_str("    any of []\n");
            return out;
        }
        let body = match second {
            Some(second) => choose!(self.d;
                1 => format!("any of [${first}, ${second}]"),
                1 => format!("all of [${first}, ${second}]"),
                1 => format!("${first} and #{second} > {}", self.d.below(5)),
                else 1 => format!("${first} and ${second}"),
            ),
            None => choose!(self.d;
                1 => format!("#{first} > {}", self.d.below(10)),
                1 => format!("#{first} >= {}", 1 + self.d.below(5)),
                else 3 => format!("${first}"),
            ),
        };
        out.push_str(&format!("    {body}\n"));
        out
    }

    fn options(&mut self) -> String {
        let mut out = String::from("  options:\n");
        if self.d.flip() {
            out.push_str(&format!(
                "    allow_zero_values = {}\n",
                self.d.pick_ref(&["true", "false"])
            ));
        }
        let long = if self.windowed { "3d" } else { "1h" };
        out.push_str(&format!("    suppression_window = {long}\n"));
        out
    }

    // --------------------------------------------------------------- searches

    fn search(&mut self) -> String {
        choose!(self.d;
            6 => self.plain_search(),
            2 => self.staged_search(),
            2 => self.outer_join_search(),
            else 2 => self.cross_join_search(),
        )
    }

    fn bare_events(&mut self, out: &mut String, indent: &str) {
        let ty = self.event_type_leaf();
        if let Ty::Enum(values) = &ty.ty {
            let value = self.d.pick_ref(values).clone();
            out.push_str(&format!("{indent}{} = \"{value}\"\n", ty.path));
        }
        for _ in 0..length(&mut self.d, 0, 3) {
            let statement = self.statement(None);
            out.push_str(&format!("{indent}{statement}\n"));
        }
    }

    /// A search's window: a unit word, a count and a unit word, a duration.
    fn search_window(&mut self, name: &str) -> String {
        self.windowed = true;
        let window = *self.d.pick_ref(&[
            "by day",
            "by 2 hour",
            "over every 5m",
            "over 10m",
            "by 1h",
            "by first 5m",
            "over every first 1h",
        ]);
        format!("match:\n    ${name} {window}\n")
    }

    fn plain_search(&mut self) -> String {
        let mut out = String::new();
        if self.d.chance(1, 3) {
            out.push_str("events:\n");
            let mut body = String::new();
            self.bare_events(&mut body, "  ");
            out.push_str(&body);
        } else {
            let mut body = String::new();
            self.bare_events(&mut body, "");
            out.push_str(&body);
        }
        let leaf = self.leaf(Self::is_str);
        let name = self.placeholder();
        out.push_str(&format!(
            "{}${name} = {}\n",
            if out.starts_with("events:") { "  " } else { "" },
            leaf.path
        ));
        let indent = "  ";
        if self.d.chance(2, 3) {
            let window = self.search_window(&name);
            out.push_str(&window.replace("    ", indent));
            let c = catalog();
            let aggregation = if self.d.flip() {
                self.d.pick_ref(&c.aggregations).clone()
            } else {
                self.d.pick_ref(&c.search_aggregations).clone()
            };
            let ints = self.leaf(Self::is_int);
            let operand = if matches!(
                aggregation.as_str(),
                "count" | "count_distinct" | "array" | "array_distinct" | "earliest" | "latest"
            ) {
                "metadata.id".to_owned()
            } else {
                ints.path
            };
            out.push_str(&format!("outcome:\n  $n = {aggregation}({operand})\n"));
            self.outcomes.push("n".to_owned());
            out.push_str(&self.tail_sections(&name));
        } else {
            out.push_str(&format!("match:\n  ${name}\n"));
            out.push_str(&self.tail_sections(&name));
        }
        out
    }

    /// One of `dedup`, `order`, `limit`, `select`, `unselect`, or two in rank order.
    fn tail_sections(&mut self, placeholder: &str) -> String {
        choose!(self.d;
            1 => self.dedup_section(),
            1 => self.order_section(placeholder),
            1 => format!("limit:\n  {}\n", 1 + self.d.below(1000)),
            1 => self.select_section(),
            1 => self.unselect_section(),
            1 => format!(
                "order:\n  ${placeholder}\nlimit:\n  {}\n",
                1 + self.d.below(50)
            ),
            else 1 => String::new(),
        )
    }

    /// `dedup:` over two fields.
    fn dedup_section(&mut self) -> String {
        let leaf = self.leaf(Self::is_str);
        let other = self.leaf(Self::is_str);
        format!("dedup:\n  {}, {}\n", leaf.path, other.path)
    }

    /// `order:` by the first outcome (the placeholder when there is none), then the placeholder.
    fn order_section(&mut self, placeholder: &str) -> String {
        let n = self
            .outcomes
            .first()
            .cloned()
            .unwrap_or_else(|| placeholder.to_owned());
        format!("order:\n  ${n} desc, ${placeholder} asc\n")
    }

    /// `select:` of a string field and an integer one.
    fn select_section(&mut self) -> String {
        let leaf = self.leaf(Self::is_str);
        format!(
            "select:\n  {}, {}\n",
            leaf.path,
            self.leaf(Self::is_int).path
        )
    }

    /// `unselect:` of a string field.
    fn unselect_section(&mut self) -> String {
        let leaf = self.leaf(Self::is_str);
        format!("unselect:\n  {}\n", leaf.path)
    }

    /// A stage and the root query that reads it.
    fn staged_search(&mut self) -> String {
        let stage = format!("{}_stage", self.d.word());
        let mut out = format!("stage {stage} {{\n");
        let mut body = String::new();
        self.bare_events(&mut body, "  ");
        out.push_str(&body);
        let leaf = self.leaf(Self::is_str);
        let host = self.placeholder();
        out.push_str(&format!("  ${host} = {}\n", leaf.path));
        out.push_str(&format!("  {}", self.search_window(&host)));
        out.push_str(&format!(
            "  outcome:\n    $bytes = sum({})\n",
            self.leaf(Self::is_int).path
        ));
        out.push_str("}\n");
        out.push_str(&format!("${host} = ${stage}.{host}\n"));
        out.push_str(&format!("match:\n  ${host}\n"));
        out.push_str(&format!("outcome:\n  $total = max(${stage}.bytes)\n"));
        self.outcomes.push("total".to_owned());
        out.push_str(&self.tail_sections(&host));
        out
    }

    /// Events joined with other events or a data table, unmatched ones kept.
    fn outer_join_search(&mut self) -> String {
        let side = choose!(self.d; 1 => "left", else 1 => "right");
        let other = choose!(self.d; 1 => "$f.principal.hostname", else 1 => "%hosts.name");
        let on = if side == "left" {
            format!("$e.principal.hostname = {other}")
        } else {
            format!("{other} = $e.principal.hostname")
        };
        format!(
            "$e.metadata.event_type = \"USER_LOGIN\"\n$f.metadata.event_type = \"USER_LOGOUT\"\n{side} join {on}\n"
        )
    }

    /// Two stages and a `cross join`.
    fn cross_join_search(&mut self) -> String {
        let (a, b) = ("per_user", "totals");
        let mut out = format!("stage {a} {{\n");
        let mut body = String::new();
        self.bare_events(&mut body, "  ");
        out.push_str(&body);
        out.push_str("  $user = principal.user.userid\n  match:\n    $user by day\n  outcome:\n    $n = count(metadata.id)\n}\n");
        out.push_str(&format!(
            "stage {b} {{\n  outcome:\n    $total = count(${a}.user)\n  limit:\n    1\n}}\n"
        ));
        out.push_str(&format!("cross join ${b}, ${a}\n"));
        out.push_str(&format!(
            "outcome:\n  $share = max(${a}.n) / max(${b}.total)\n"
        ));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every alternative of every `choose!` and `dispatch!` of this file is
    /// written (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("yaral.rs"),
            0x4029_0775_e59a_4b92,
            |written| {
                for bytes in super::super::tests::buffers(6_000, 0x3165) {
                    written.add(&query(&mut Unstructured::new(&bytes)));
                }
            },
        );
    }

    /// What `f` writes over 600 texts' worth of draws.
    fn written(f: impl Fn(&mut Gen<'_, '_>) -> String) -> Vec<String> {
        super::super::tests::buffers(600, 0x3165)
            .iter()
            .map(|buffer| {
                let mut u = Unstructured::new(buffer);
                let mut generator = Gen {
                    d: Draw::new(&mut u),
                    flaws: Flaws::draw(&mut Draw::new(&mut Unstructured::new(&[0; 8])), 0),
                    depth: Depth::new(2),
                    udm: Udm::cached(),
                    events: Vec::new(),
                    placeholders: Vec::new(),
                    outcomes: Vec::new(),
                    windowed: false,
                    lists: 0,
                };
                f(&mut generator)
            })
            .collect()
    }

    /// The catalogue's functions all close their arity today, so no census draw
    /// tells these rules apart: they are held here, on arities it may hold tomorrow.
    #[test]
    fn a_call_takes_each_count_of_its_arity_and_an_open_one_takes_one_more() {
        assert_eq!(arity(1, None), (1, 2));
        assert_eq!(arity(2, None), (2, 3));
        assert_eq!(arity(2, Some(2)), (2, 2));
        assert_eq!(arity(1, Some(5)), (1, 3));
        let counts = |min: usize, max: usize| -> std::collections::BTreeSet<String> {
            written(|g| g.argument_count(min, max).to_string())
                .into_iter()
                .collect()
        };
        assert_eq!(counts(1, 3), ["1", "2", "3"].map(String::from).into());
        assert_eq!(counts(2, 2), ["2"].map(String::from).into());
        assert_eq!(counts(3, 1), ["3"].map(String::from).into());
    }

    #[test]
    fn yaral_predicates_take_the_arguments_of_their_name_and_nocase_only_for_a_regex() {
        for text in written(|g| g.predicate_argument("re.regex")) {
            assert!(text.starts_with('/') || text.starts_with('`'), "{text}");
        }
        for text in written(|g| g.predicate_argument("net.ip_in_range_cidr")) {
            assert_eq!(text, "\"10.0.0.0/8\"");
        }
        for text in written(|g| g.predicate_argument("strings.contains")) {
            assert!(text.starts_with('"') && text != "\"10.0.0.0/8\"", "{text}");
        }
        let predicates = written(|g| g.predicate(Some("e")));
        // The field comes first, and no other argument is a field.
        for text in &predicates {
            let (_, arguments) = text.split_once('(').unwrap_or_else(|| panic!("{text}"));
            assert!(arguments.starts_with("$e."), "{text}");
            for later in arguments.split(", ").skip(1) {
                assert!(later.starts_with(['"', '/', '`']), "{text}");
            }
        }
        let regexes: Vec<&String> = predicates
            .iter()
            .filter(|t| t.starts_with("re.regex("))
            .collect();
        assert!(regexes.iter().any(|t| t.ends_with(" nocase")));
        assert!(regexes.iter().any(|t| !t.ends_with(" nocase")));
        assert!(
            predicates
                .iter()
                .filter(|t| !t.starts_with("re.regex("))
                .all(|t| !t.ends_with(" nocase")),
            "nocase on a predicate that is not a regex"
        );
    }

    #[test]
    fn yaral_memberships_and_graph_setups_are_written_whole() {
        let memberships = written(|g| g.membership(Some("e")));
        for text in &memberships {
            assert!(text.starts_with("$e.") && text.contains(" in "), "{text}");
        }
        for form in [" in regex %", " in cidr %", " in %"] {
            assert!(memberships.iter().any(|t| t.contains(form)), "{form}");
        }
        for text in written(|g| g.graph_rule("HEAD".to_owned())) {
            assert!(text.starts_with("HEAD  setup:\n    graph_"), "{text}");
            assert!(
                text.ends_with("}\n") && text.contains("  condition:\n"),
                "{text}"
            );
        }
    }

    #[test]
    fn yaral_outcomes_are_aggregations_counts_negatives_ifs_and_conditions() {
        for text in written(|g| g.aggregation_outcome("e")) {
            let (name, rest) = text.split_once("($e.").unwrap_or_else(|| panic!("{text}"));
            assert!(!name.is_empty() && rest.ends_with(')'), "{text}");
        }
        for text in written(|g| g.distinct_outcome("e")) {
            assert!(text.starts_with("count_distinct($e."), "{text}");
        }
        let signed = written(|g| g.negative_or_text());
        assert!(signed.iter().any(|t| t.starts_with('-') && t.len() > 1));
        assert!(
            signed
                .iter()
                .any(|t| t.starts_with('"') && t.ends_with('"'))
        );
        for text in written(|g| g.if_outcome("e")) {
            assert!(text.starts_with("if($e.") && text.ends_with(')'), "{text}");
        }
        for text in written(|g| g.condition("a", None)) {
            assert!(
                text.starts_with("  condition:\n    ") && text.ends_with('\n'),
                "{text}"
            );
            assert!(text.contains('a'), "{text}");
        }
        for text in written(|g| g.condition("a", Some("b"))) {
            assert!(
                text.starts_with("  condition:\n    ") && text.contains('b'),
                "{text}"
            );
        }
    }

    #[test]
    fn yaral_tail_sections_are_one_clause_or_none() {
        let tails = written(|g| g.tail_sections("host"));
        assert!(tails.iter().any(String::is_empty));
        for head in [
            "dedup:\n  ",
            "order:\n  $",
            "limit:\n  ",
            "select:\n  ",
            "unselect:\n  ",
        ] {
            assert!(tails.iter().any(|t| t.starts_with(head)), "{head}");
        }
        assert!(
            tails
                .iter()
                .any(|t| t.starts_with("order:\n  $host\nlimit:\n  "))
        );
        for text in written(|g| g.dedup_section()) {
            assert!(
                text.starts_with("dedup:\n  ") && text.contains(", "),
                "{text}"
            );
        }
        for text in written(|g| g.order_section("host")) {
            assert_eq!(text, "order:\n  $host desc, $host asc\n");
        }
        for text in written(|g| g.select_section()) {
            assert!(
                text.starts_with("select:\n  ") && text.contains(", "),
                "{text}"
            );
        }
        for text in written(|g| g.unselect_section()) {
            assert!(
                text.starts_with("unselect:\n  ") && text.len() > 12,
                "{text}"
            );
        }
    }

    #[test]
    fn yaral_transforms_take_exactly_one_string() {
        let transforms = catalog()
            .transforms
            .iter()
            .map(|(n, _, _)| n.as_str())
            .collect::<Vec<_>>();
        assert!(!transforms.is_empty());
        let functions = opentide_yaral::catalog::Functions::cached();
        for name in transforms {
            let f = functions
                .all()
                .find(|f| f.name == name)
                .unwrap_or_else(|| panic!("{name}"));
            assert_eq!((f.min_args, f.max_args), (1, Some(1)), "{name}");
            assert_eq!(f.result.as_deref(), Some("STRING"), "{name}");
        }
    }

    #[test]
    fn yaral_leaf_never_draws_a_bytes_field() {
        let udm = Udm::cached();
        let (mut ints, mut bytes_fields, mut floats, mut fallbacks, mut enums) = (0, 0, 0, 0, 0);
        for buffer in super::super::tests::buffers(300, 0x3165) {
            let mut u = Unstructured::new(&buffer);
            let mut generator = Gen {
                d: Draw::new(&mut u),
                flaws: Flaws::draw(&mut Draw::new(&mut Unstructured::new(&[0; 8])), 0),
                depth: Depth::new(2),
                udm,
                events: Vec::new(),
                placeholders: Vec::new(),
                outcomes: Vec::new(),
                windowed: false,
                lists: 0,
            };
            for _ in 0..20 {
                let leaf = generator.leaf(Gen::is_int);
                if !matches!(leaf.ty, Ty::Int) {
                    // The fallback after forty walks that found none.
                    assert_eq!(leaf.path, "principal.hostname");
                    fallbacks += 1;
                    continue;
                }
                let any = generator.leaf(|_| true);
                floats += usize::from(matches!(any.ty, Ty::Float));
                if let Ty::Enum(values) = &any.ty {
                    assert!(!values.is_empty(), "an enum without values: {}", any.path);
                    enums += 1;
                }
                let mut message = udm.message(&udm.roots.event);
                let mut last = None;
                for segment in leaf.path.split('.') {
                    let field = message.and_then(|m| m.fields.iter().find(|f| f.name == segment));
                    assert!(
                        field.is_some_and(|f| !f.deprecated),
                        "a deprecated field: {}",
                        leaf.path
                    );
                    last = field;
                    message = field.and_then(|f| match udm.kind_of(f) {
                        TypeKind::Message(next) => Some(next),
                        _ => None,
                    });
                }
                if let Some(field) = last {
                    ints += 1;
                    if field.ty == "bytes" {
                        bytes_fields += 1;
                    }
                }
            }
        }
        assert!(ints > 100, "integer leaves drawn: {ints}");
        assert_eq!(bytes_fields, 0, "a bytes field was drawn as an integer");
        assert!(fallbacks * 2 < ints, "fallbacks: {fallbacks} of {ints}");
        assert!(enums > 0, "an enum leaf is drawn");
        assert!(floats > 0, "a double or float leaf is drawn as a float");
    }
}
