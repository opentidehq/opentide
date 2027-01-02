//! A module for a person: what its query does, stage by stage, and what of it
//! nobody knows or the query does not say.
//!
//! [`text`] reads top to bottom, as the rows go. It is no format: nothing reads
//! it back, it may change with any release, and it leaves out what is as usual
//! (the JSON has it all). [`Notes`] is the part an author
//! has to see first.
//!
//! Verus: out of scope (rule 1): it prints; what the module means is what
//! `opentide_mir` says it does

use std::fmt::Write as _;
use std::rc::Rc;

use opentide_mir::{Json, Kind as Is};

/// The longest expression that stays on the line of its stage.
const LINE: usize = 90;

/// Something the vendor does not say, on which the result depends.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Open {
    /// The name of the question: `kql::mv_expand_row_limit`.
    pub id: String,
    /// What is not known.
    pub reason: String,
    /// Where the query depends on it, when no exclusion added it.
    pub at: Option<(usize, usize)>,
    /// The exclusion that added it.
    pub exclusion: Option<String>,
}

/// A part whose answer cannot be computed from the query.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Closed {
    /// What the vendor calls it.
    pub name: String,
    /// `closed`, `unresolved`, `unsupported` or `dynamic`.
    pub why: String,
    /// Whether it is only the reading of a column as another type, which matters
    /// where the column holds a value of a type that the query does not expect.
    pub conversion: bool,
    /// Where the query has it, when no exclusion added it.
    pub at: Option<(usize, usize)>,
    /// The exclusion that added it.
    pub exclusion: Option<String>,
}

/// A limit that the query does not write.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Added {
    /// What it limits: `set max`.
    pub of: String,
    /// How much.
    pub value: String,
    /// `default`, which the rule may change, or `engine`, which it may not.
    pub from: String,
    /// Where it holds, when no exclusion added it.
    pub at: Option<(usize, usize)>,
    /// The exclusion that added it.
    pub exclusion: Option<String>,
}

/// What an author does not see in the query, in the order of the module.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Notes {
    /// The open values.
    pub open: Vec<Open>,
    /// The boxes.
    pub closed: Vec<Closed>,
    /// The limits.
    pub added: Vec<Added>,
}

/// What a part of a module is of.
#[derive(Clone, Default)]
struct Of {
    /// Its place in the query.
    at: Option<(usize, usize)>,
    /// The exclusion that added it.
    exclusion: Option<Rc<str>>,
}

/// The notes of a module.
#[must_use]
pub fn notes(module: &Json) -> Notes {
    let mut notes = Notes::default();
    // Its own stack: a module may nest deep. Each is a value, the name of its key,
    // what it is part of, its place or the exclusion that added it, and what the
    // conversion above it converts.
    let mut todo = vec![(module, "", String::new(), Of::default(), None::<Rc<str>>)];
    while let Some((json, key, part, of, inside)) = todo.pop() {
        match &json.kind {
            Is::Object(members) => {
                let around = of.clone();
                let of = match exclusions(json).as_slice() {
                    [] => Of {
                        at: place(json).or(of.at),
                        exclusion: of.exclusion,
                    },
                    [name, ..] => Of {
                        at: None,
                        exclusion: Some((*name).into()),
                    },
                };
                let (at, exclusion) = (of.at, of.exclusion.as_deref().map(str::to_owned));
                let inside = conversion(json).map_or(inside, |(read, _)| Some(plain(read).into()));
                if let (Some(_), Some(id)) = (json_get(json, "open"), word(json, "id")) {
                    let one = Open {
                        id: id.to_owned(),
                        reason: word(json, "reason").unwrap_or_default().to_owned(),
                        at,
                        exclusion: exclusion.clone(),
                    };
                    if !notes.open.contains(&one) {
                        notes.open.push(one);
                    }
                }
                if let (Some(name), Some(why)) = (word(json, "box"), word(json, "why")) {
                    let one = Closed {
                        name: name.to_owned(),
                        why: why.to_owned(),
                        // Not what it converts, which can be a box itself.
                        conversion: inside.is_some()
                            && matches!(listed(json, "args"), [of] if Some(plain(of).as_str()) == inside.as_deref()),
                        at,
                        exclusion: exclusion.clone(),
                    };
                    if !notes.closed.contains(&one) {
                        notes.closed.push(one);
                    }
                }
                if let (Some(value), Some(from @ ("default" | "engine"))) =
                    (json_get(json, "value"), word(json, "from"))
                {
                    let one = Added {
                        of: format!("{part} {key}").trim().to_owned(),
                        value: plain(value),
                        from: from.to_owned(),
                        at,
                        exclusion: exclusion.clone(),
                    };
                    if !notes.added.contains(&one) {
                        notes.added.push(one);
                    }
                }
                let part = ["node", "agg", "call"]
                    .into_iter()
                    .find_map(|kind| word(json, kind))
                    .map_or(part, str::to_owned);
                for (name, below) in members.iter().rev() {
                    let part = match name.as_str() {
                        "schedule" | "cap" | "suppression" | "dedup" | "trigger" | "guardrails" => {
                            name.clone()
                        }
                        _ => part.clone(),
                    };
                    // An exclusion's filter reads rows that are not the exclusion's.
                    let of = if name == "input" { &around } else { &of };
                    todo.push((below, name.as_str(), part, of.clone(), inside.clone()));
                }
            }
            Is::List(all) => {
                for below in all.iter().rev() {
                    todo.push((below, key, part.clone(), of.clone(), inside.clone()));
                }
            }
            _ => {}
        }
    }
    notes
}

/// The module as text.
#[must_use]
pub fn text(module: &Json) -> String {
    let mut page = Page(String::new());
    if let Some(Is::Object(plans)) = json_get(module, "plans").map(|plans| &plans.kind) {
        let named = plans.iter().filter(|(name, _)| name != "main");
        for (name, plan) in named.chain(plans.iter().filter(|(name, _)| name == "main")) {
            if name != "main" || plans.len() > 1 {
                page.line(0, name);
                page.plan(plan, 1);
            } else {
                page.plan(plan, 0);
            }
        }
    }
    if let Some(alert) = json_get(module, "alert").filter(|of| !matches!(of.kind, Is::Null)) {
        page.line(0, "alert");
        if let Is::Object(members) = &alert.kind {
            for (name, of) in members {
                page.line(
                    1,
                    &format!("{}: {}", name.replace('_', " "), setting(name, of)),
                );
            }
        }
    }
    page.0
}

fn json_get<'j>(json: &'j Json, key: &str) -> Option<&'j Json> {
    match &json.kind {
        Is::Object(members) => members.iter().find(|(name, _)| name == key).map(|(_, v)| v),
        _ => None,
    }
}

fn word<'j>(json: &'j Json, key: &str) -> Option<&'j str> {
    match json_get(json, key).map(|of| &of.kind) {
        Some(Is::Str(text)) => Some(text),
        _ => None,
    }
}

fn listed<'j>(json: &'j Json, key: &str) -> &'j [Json] {
    match json_get(json, key).map(|of| &of.kind) {
        Some(Is::List(all)) => all,
        _ => &[],
    }
}

/// Where the query writes it: `[start, end]`.
fn place(json: &Json) -> Option<(usize, usize)> {
    match listed(json, "at") {
        [from, to] => match (&from.kind, &to.kind) {
            (Is::Int(from), Is::Int(to)) => {
                Some((usize::try_from(*from).ok()?, usize::try_from(*to).ok()?))
            }
            _ => None,
        },
        _ => None,
    }
}

/// The exclusions that a part names as what added it.
fn exclusions(json: &Json) -> Vec<&str> {
    listed(json, "via")
        .iter()
        .filter_map(|step| word(step, "name")?.strip_prefix("exclusion::"))
        .collect()
}

/// Lines, each behind its margin.
struct Page(String);

impl Page {
    fn line(&mut self, deep: usize, of: &str) {
        let _ = writeln!(self.0, "{:1$}{of}", "", deep * 2);
    }

    /// A word before a list: on its line, or below it where the list is long.
    fn list(&mut self, deep: usize, word: &str, all: &[String]) {
        let one = all.join(", ");
        if word.chars().count() + one.chars().count() < LINE {
            self.line(deep, format!("{word} {one}").trim_end());
        } else {
            self.line(deep, word);
            for of in all {
                self.line(deep + 1, of);
            }
        }
    }

    /// A plan: its inputs first, as the rows go.
    fn plan(&mut self, plan: &Json, deep: usize) {
        // The nodes of one chain, the last first.
        let mut chain = vec![plan];
        while let Some(input) = chain.last().and_then(|node| json_get(node, "input")) {
            chain.push(input);
        }
        for node in chain.into_iter().rev() {
            self.node(node, deep);
        }
    }

    fn node(&mut self, node: &Json, deep: usize) {
        let kind = word(node, "node").unwrap_or("rows");
        let name = |key: &str| json_get(node, key).map(bare).unwrap_or_default();
        let and = |name: &str| json_get(node, name).map(plain).unwrap_or_default();
        match kind {
            "source" => self.line(
                deep,
                &format!("rows of {}{}", name("name"), rest(node, &["name"])),
            ),
            "ref" => self.line(deep, &format!("rows of the plan {}", name("plan"))),
            "filter" => {
                let head = match exclusions(node).as_slice() {
                    [] => format!("where{}", rest(node, &["where"])),
                    [one] => format!("where, by the exclusion {one}"),
                    all => format!("where, by the exclusions {}", all.join(", ")),
                };
                let engine = word(node, "from") == Some("engine");
                let by = if engine && !exclusions(node).is_empty() {
                    " (from: engine)"
                } else {
                    ""
                };
                self.line(deep, &format!("{head}{by}"));
                if let Some(of) = json_get(node, "where") {
                    self.predicate(of, deep + 1);
                }
            }
            "map" => {
                let set = pairs(node, "set");
                if !set.is_empty() {
                    self.list(deep, "set", &set);
                }
                for key in ["keep", "keep_like", "drop", "drop_like"] {
                    if json_get(node, key).is_some() {
                        let word = key.replace('_', " columns ");
                        self.list(deep, &word, &items(node, key));
                    }
                }
                let more = rest(node, &["set", "keep", "keep_like", "drop", "drop_like"]);
                if !more.is_empty() {
                    self.line(deep, more.trim_start());
                }
            }
            "group" | "window" => {
                let key = if kind == "group" { "keys" } else { "partition" };
                let by = if kind == "group" {
                    pairs(node, key)
                } else {
                    items(node, key)
                };
                if by.is_empty() {
                    self.line(deep, &format!("{kind} of all rows"));
                } else {
                    self.list(deep, &format!("{kind} by"), &by);
                }
                for of in listed(node, "aggs") {
                    self.line(deep + 1, &aggregate(of));
                }
                let more = rest(node, &[key, "aggs"]);
                if !more.is_empty() {
                    self.line(deep + 1, more.trim_start());
                }
            }
            "keep" => {
                let by = items(node, "order");
                let mut said = format!("keep the first {}", and("n"));
                if !listed(node, "per").is_empty() {
                    let _ = write!(said, " of each {}", items(node, "per").join(", "));
                }
                if by.is_empty() {
                    said.push_str(", which the engine picks");
                } else {
                    let _ = write!(said, " by {}", by.join(", "));
                }
                said.push_str(&rest(node, &["n", "per", "order"]));
                self.line(deep, &said);
            }
            _ => self.other(node, kind, deep),
        }
    }

    /// A node that joins others, or is rare: its keys as they are, and each
    /// plan and predicate in it below.
    fn other(&mut self, node: &Json, kind: &str, deep: usize) {
        self.line(deep, kind);
        let Is::Object(members) = &node.kind else {
            return;
        };
        for (name, of) in members {
            match name.as_str() {
                "node" | "at" | "via" | "input" => {}
                "left" | "right" | "plan" | "link" if json_get(of, "node").is_some() => {
                    self.line(deep + 1, name);
                    self.plan(of, deep + 2);
                }
                "inputs" => {
                    for (number, of) in listed(node, "inputs").iter().enumerate() {
                        self.line(deep + 1, &format!("input {number}"));
                        self.plan(of, deep + 2);
                    }
                }
                "steps" | "until" => {
                    let steps = match &of.kind {
                        Is::List(all) => all.as_slice(),
                        _ => std::slice::from_ref(of),
                    };
                    for step in steps {
                        let more = rest(step, &["name", "input", "where"]);
                        let called = word(step, "name").unwrap_or_default();
                        self.line(deep + 1, format!("{name} {called}{more}").trim_end());
                        if let Some(input) = json_get(step, "input") {
                            self.plan(input, deep + 2);
                        }
                        if let Some(of) = json_get(step, "where") {
                            self.line(deep + 2, "where");
                            self.predicate(of, deep + 3);
                        }
                    }
                }
                "where" => {
                    self.line(deep + 1, "where");
                    self.predicate(of, deep + 2);
                }
                "aggs" => {
                    for of in listed(node, "aggs") {
                        self.line(deep + 1, &aggregate(of));
                    }
                }
                _ => {
                    let said = format!("{}: {}", name.replace('_', " "), setting(name, of));
                    self.line(deep + 1, &said);
                }
            }
        }
    }

    fn predicate(&mut self, of: &Json, deep: usize) {
        let whole = plain(of);
        if whole.chars().count() <= LINE {
            self.line(deep, &whole);
            return;
        }
        for (key, says) in [("all", "all of"), ("any", "any of")] {
            if json_get(of, key).is_some() {
                self.line(deep, says);
                for part in listed(of, key) {
                    self.predicate(part, deep + 1);
                }
                return;
            }
        }
        if let Some(part) = json_get(of, "not") {
            self.line(deep, "not");
            self.predicate(part, deep + 1);
            return;
        }
        // One test: what it tests, then its values, however many.
        if let Some(tested) = json_get(of, "test") {
            let values = values(of);
            if values.len() > 1 {
                self.line(
                    deep,
                    &format!("{} {}{}", plain(tested), operator(of, true), options(of)),
                );
                let mut row = String::new();
                for value in values {
                    if !row.is_empty() && row.chars().count() + value.chars().count() > LINE {
                        self.line(deep + 1, row.trim_end());
                        row.clear();
                    }
                    row.push_str(&value);
                    row.push_str(", ");
                }
                self.line(deep + 1, row.trim_end_matches(", "));
                return;
            }
        }
        self.line(deep, &whole);
    }
}

/// The keys of an object that its line has not said yet.
fn rest(of: &Json, said: &[&str]) -> String {
    let Is::Object(members) = &of.kind else {
        return String::new();
    };
    let more: Vec<String> = members
        .iter()
        .filter(|(name, _)| {
            !matches!(
                name.as_str(),
                "node" | "input" | "at" | "via" | "agg" | "call"
            ) && !said.contains(&name.as_str())
        })
        .map(|(name, of)| format!("{}: {}", name.replace('_', " "), setting(name, of)))
        .collect();
    if more.is_empty() {
        String::new()
    } else {
        format!(" ({})", more.join(", "))
    }
}

/// `[name, term]` pairs: `name = term`, or the name alone for a column that
/// keeps it.
fn pairs(of: &Json, key: &str) -> Vec<String> {
    listed(of, key)
        .iter()
        .map(|pair| match &pair.kind {
            Is::List(two) => match two.as_slice() {
                [name, term] => {
                    let (name, term) = (bare(name), plain(term));
                    if name == term {
                        name
                    } else {
                        format!("{name} = {term}")
                    }
                }
                _ => plain(pair),
            },
            _ => plain(pair),
        })
        .collect()
}

fn items(of: &Json, key: &str) -> Vec<String> {
    listed(of, key).iter().map(bare).collect()
}

/// A name without its quotes, and anything else as [`plain`] has it.
fn bare(of: &Json) -> String {
    match &of.kind {
        Is::Str(name) => name.clone(),
        _ => plain(of),
    }
}

/// An option: a word of the module's own is bare, and a text of the query, which
/// may hold anything, keeps its quotes.
fn setting(name: &str, of: &Json) -> String {
    match name {
        "pattern" | "flags" | "separator" | "text" | "title" => plain(of),
        _ => bare(of),
    }
}

fn aggregate(of: &Json) -> String {
    let what = json_get(of, "of").map(plain).unwrap_or_default();
    format!(
        "{} = {}({what}){}",
        word(of, "name").unwrap_or_default(),
        word(of, "agg").unwrap_or_default(),
        rest(of, &["name", "of"])
    )
}

/// The values a test compares with; those of a constant list are its own.
fn values(test: &Json) -> Vec<String> {
    match listed(test, "values") {
        [one] => match json_get(one, "const").map(|of| &of.kind) {
            Some(Is::List(all)) => all.iter().map(plain).collect(),
            _ => vec![plain(one)],
        },
        all => all.iter().map(plain).collect(),
    }
}

/// What a test does, and each thing that is not as usual about it.
fn operator(test: &Json, several: bool) -> String {
    let negated = is_negated(test);
    let name = json_get(test, "op").map(bare).unwrap_or_default();
    let (plain, opposite) = match name.as_str() {
        "eq" if several => ("is", "is not"),
        "eq" => ("=", "!="),
        "lt" => ("<", "not <"),
        "le" => ("<=", "not <="),
        "gt" => (">", "not >"),
        "ge" => (">=", "not >="),
        "prefix" => ("starts with", "does not start with"),
        "suffix" => ("ends with", "does not end with"),
        "contains" => ("contains", "does not contain"),
        "glob" => ("is like", "is not like"),
        "regex" => ("matches", "does not match"),
        "word" => ("has the word", "does not have the word"),
        "cidr" => ("is in the network", "is not in the network"),
        other => (other, "not"),
    };
    let mut said = match (negated, opposite) {
        (false, _) => plain.to_owned(),
        (true, "not") => format!("not {plain}"),
        (true, opposite) => opposite.to_owned(),
    };
    if several {
        said.push_str(match word(test, "match") {
            Some("all") => " all of",
            _ => " any of",
        });
    }
    said
}

/// Whether a test is for the opposite. Its `missing` is of the whole, so what is
/// said of a missing value stands outside.
fn is_negated(test: &Json) -> bool {
    matches!(
        json_get(test, "negated").map(|of| &of.kind),
        Some(Is::Bool(true))
    )
}

/// A term, a predicate or a setting, on one line.
fn plain(of: &Json) -> String {
    let get = |key: &str| json_get(of, key);
    match &of.kind {
        Is::Null => return "missing".to_owned(),
        Is::Bool(it) => return it.to_string(),
        Is::Int(it) => return it.to_string(),
        Is::Huge(minus, digits) => return format!("{}{digits}", if *minus { "-" } else { "" }),
        Is::Real(bits) => return f64::from_bits(*bits).to_string(),
        Is::Str(it) => return format!("{it:?}"),
        Is::List(all) => {
            let all: Vec<String> = all.iter().map(plain).collect();
            return format!("[{}]", all.join(", "));
        }
        Is::Object(_) => {}
    }
    let joined = |key: &str, by: &str| {
        let all: Vec<String> = listed(of, key)
            .iter()
            .map(|part| {
                if json_get(part, "all").or(json_get(part, "any")).is_some() {
                    format!("({})", plain(part))
                } else {
                    plain(part)
                }
            })
            .collect();
        all.join(by)
    };
    if let Some(name) = word(of, "field").or(word(of, "held")) {
        let side = word(of, "of")
            .map(|side| format!("{side}."))
            .unwrap_or_default();
        return format!("{side}{name}");
    }
    if let Some(it) = get("const") {
        return match word(of, "type") {
            Some("time" | "duration" | "ip" | "real") => bare(it),
            _ => plain(it),
        };
    }
    if let Some(id) = get("open").and(word(of, "id")) {
        return not_known(of, id);
    }
    if let (Some(value), Some(from)) = (get("value"), word(of, "from")) {
        let from = if from == "rule" { "" } else { from };
        let sign = if from.is_empty() { "" } else { " by " };
        return format!("{}{sign}{from}", bare(value));
    }
    if let Some(name) = word(of, "box") {
        let all: Vec<String> = listed(of, "args").iter().map(plain).collect();
        return format!("<{name}({}), not computed>", all.join(", "));
    }
    if get("all").is_some() {
        return joined("all", " and ");
    }
    if get("any").is_some() {
        return joined("any", " or ");
    }
    if let Some(part) = get("not") {
        return format!("not ({})", plain(part));
    }
    if let Some(part) = get("settle") {
        return format!("({}, else false)", plain(part));
    }
    if let Some(part) = get("present") {
        return format!("{} is present", plain(part));
    }
    if let Some(part) = get("lit").or(get("truth")).or(get("bool")).or(get("run")) {
        return bare(part);
    }
    if let Some(tested) = get("test") {
        return tests(of, tested);
    }
    if let Some(name) = word(of, "call") {
        return called(of, name);
    }
    if let Some((read, to)) = conversion(of) {
        return format!("{} as {to}", plain(read));
    }
    if get("choose").is_some() {
        return choice(of);
    }
    if let Some(by) = get("by").filter(|_| get("dir").is_some()) {
        let down = if word(of, "dir") == Some("desc") {
            " downwards"
        } else {
            ""
        };
        return format!("{}{down}{}", plain(by), rest(of, &["by", "dir"]));
    }
    if let Some(it) = of_a_list(of) {
        return it;
    }
    let more = rest(of, &[]);
    format!(
        "{{{}}}",
        more.trim_start_matches(" (").trim_end_matches(')')
    )
}

/// A condition on the elements of a list, one of them, and the list of every column of the row.
fn of_a_list(of: &Json) -> Option<String> {
    for which in ["some", "every"] {
        if let (Some(list), Some(each), Some(test)) =
            (json_get(of, which), word(of, "as"), json_get(of, "where"))
        {
            let test = match plain(test) {
                // Brackets say where the condition of one element ends.
                several if listed(test, "all").len() + listed(test, "any").len() > 1 => {
                    format!("({several})")
                }
                one => one,
            };
            return Some(format!("{which} {each} of {} where {test}", plain(list)));
        }
    }
    if let Some(each) = word(of, "element") {
        return Some(each.to_string());
    }
    (word(of, "row") == Some("columns")).then(|| "the row's columns".to_string())
}

/// A value that no document of the vendor gives.
fn not_known(of: &Json, id: &str) -> String {
    let like = json_get(of, "example")
        .map(|of| format!(", such as {}", plain(of)))
        .or_else(|| {
            let ways = listed(of, "open");
            (!ways.is_empty()).then(|| {
                let ways: Vec<String> = ways.iter().map(plain).collect();
                format!(": {}", ways.join(" or "))
            })
        })
        .unwrap_or_default();
    format!("<not known, {id}{like}>")
}

/// A call, with the signs of arithmetic where it has two operands.
fn called(of: &Json, name: &str) -> String {
    let all: Vec<String> = listed(of, "args").iter().map(plain).collect();
    let sign = match name {
        "add" => " + ",
        "subtract" => " - ",
        "multiply" => " * ",
        _ => "",
    };
    let more = rest(of, &["args"]);
    if !sign.is_empty() && all.len() == 2 && more.is_empty() {
        return format!("({})", all.join(sign));
    }
    format!("{name}({}){more}", all.join(", "))
}

/// A value that depends on tests.
fn choice(of: &Json) -> String {
    let mut said = String::from("(");
    for case in listed(of, "choose") {
        if let Is::List(two) = &case.kind
            && let [when, then] = two.as_slice()
        {
            let _ = write!(said, "if {} then {}, ", plain(when), plain(then));
        }
    }
    let other = json_get(of, "else").map_or_else(|| "missing".to_owned(), plain);
    let _ = write!(said, "else {other})");
    said
}

/// A value that is only read as another type, whatever type it has: the value,
/// and the type. A lowering writes one for each column whose type the query does
/// not say, with a case for each type the column may have.
fn conversion(of: &Json) -> Option<(&Json, &str)> {
    let [first, ..] = listed(of, "choose") else {
        return None;
    };
    let Is::List(two) = &first.kind else {
        return None;
    };
    let tested = json_get(two.first()?, "test")?;
    // It asks for the type, or for the JSON of a list that it writes as a text.
    let asks = matches!(word(tested, "call"), Some("type_of" | "to_json"));
    let [read] = asks.then(|| listed(tested, "args"))? else {
        return None;
    };
    let same = plain(read);
    let mut to = None;
    // Every value it may give is that one, converted, or is none.
    let mut todo = vec![of];
    while let Some(one) = todo.pop() {
        if json_get(one, "choose").is_some() {
            for case in listed(one, "choose") {
                let Is::List(two) = &case.kind else {
                    return None;
                };
                todo.push(two.get(1)?);
            }
            todo.extend(json_get(one, "else"));
        } else if matches!(word(one, "call"), Some("cast" | "coalesce")) {
            to = to.or(word(one, "to"));
            todo.extend(listed(one, "args"));
        } else if word(one, "box").is_some() {
            todo.extend(listed(one, "args"));
        } else if let Some(written) = as_json(one) {
            todo.push(written);
        } else if json_get(one, "const").is_none() && plain(one) != same {
            return None;
        }
    }
    Some((read, to.unwrap_or("string")))
}

/// The value whose JSON a term is, also one whose escapes are replaced for a
/// search (`dynamic::search::each` of KQL's profile).
fn as_json(of: &Json) -> Option<&Json> {
    match word(of, "call")? {
        "to_json" => listed(of, "args").first(),
        "replace" => as_json(listed(of, "args").first()?),
        _ => None,
    }
}

/// A test on one line, with each option that changes what it means.
fn tests(of: &Json, tested: &Json) -> String {
    let values = values(of);
    let several = values.len() != 1;
    let mut said = format!("{} {}", plain(tested), operator(of, several));
    if several {
        let _ = write!(said, " [{}]", values.join(", "));
    } else {
        let _ = write!(said, " {}", values.join(", "));
    }
    said.push_str(&options(of));
    said
}

/// The options of a test that change what it means.
fn options(of: &Json) -> String {
    let mut more = Vec::new();
    match json_get(of, "case").map(bare).as_deref() {
        None | Some("exact") => {}
        Some("ascii") => more.push("any case of a to z".to_owned()),
        Some("simple" | "full") => more.push("any case".to_owned()),
        Some(other) => more.push(format!("case: {other}")),
    }
    for key in [
        "as",
        "elements",
        "dialect",
        "flags",
        "span",
        "part",
        "wildcards",
    ] {
        match json_get(of, key).map(bare) {
            None => {}
            Some(usual)
                if matches!(
                    (key, usual.as_str()),
                    ("part" | "elements", "whole")
                        | ("elements", "any")
                        | ("span", "part")
                        | ("flags", "")
                ) => {}
            Some(value) => more.push(format!("{key}: {value}")),
        }
    }
    match json_get(of, "missing").map(bare).as_deref() {
        // As a filter has it without a word: such a row does not pass.
        None | Some("false" | "unknown") => {}
        Some("true") => more.push("true without a value".to_owned()),
        Some(other) => more.push(format!("without a value: {other}")),
    }
    if more.is_empty() {
        String::new()
    } else {
        format!(" ({})", more.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What an exclusion adds has its name and not the place of what is around it, and
    /// the rows that its filter reads are not its own.
    #[test]
    fn what_an_exclusion_adds_has_its_name() {
        let call = |name: &str, more: &str| {
            format!(
                r#"{{"test":{{"box":"{name}","args":[],"reads":"args","why":"closed"{more}}},"op":"eq","values":[{{"const":1}}],"missing":false}}"#
            )
        };
        let text = format!(
            r#"{{"mir":"1.0","language":"test","profile":"test/1","plans":{{"main":{{
                "node":"filter","at":[0,9],"where":{},"input":{{
                "node":"filter","from":"rule","via":[{{"name":"exclusion::lab","definition":"rule"}}],"where":{},"input":{{
                "node":"filter","where":{},"input":{{"node":"source","name":"events"}}}}}}}}}},"alert":null}}"#,
            call("last", ""),
            call("mine", ""),
            call("first", r#","at":[2,4]"#),
        );
        let module = opentide_mir::read(&text).unwrap();
        let notes = notes(module.json());
        let mut found: Vec<_> = notes
            .closed
            .iter()
            .map(|one| (one.name.as_str(), one.at, one.exclusion.as_deref()))
            .collect();
        found.sort_unstable();
        assert_eq!(
            found,
            [
                ("first", Some((2, 4)), None),
                ("last", Some((0, 9)), None),
                ("mine", None, Some("lab")),
            ]
        );
        let page = super::text(module.json());
        assert!(page.contains("where, by the exclusion lab\n"), "{page}");
    }
}
