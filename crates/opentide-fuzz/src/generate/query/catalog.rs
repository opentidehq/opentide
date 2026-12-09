//! What the query generators read at run time (#2769): the engines' catalogs.
//!
//! KQL's is `opentide_kql::Catalog` (Sentinel, with Defender's tables), SPL's
//! `opentide_spl::Catalog`: the rows the engines compile in and analyse with, read
//! once and shared.

use std::sync::OnceLock;

/// A function a query can call: its name, how many parameters it must have and
/// how many it takes at most (a call is drawn with 0 to 3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    /// The name, as written in a call.
    pub name: String,
    /// Parameters a call must give.
    pub required: usize,
    /// Parameters the function takes (3 or more when it is variadic).
    pub parameters: usize,
}

impl Function {
    /// The number of arguments of a call that is as written: from what is
    /// required to what is taken, at most 3, picked by `pick` among `0..n`.
    pub fn arity(&self, pick: impl FnOnce(usize) -> usize) -> usize {
        let low = self.required.min(3);
        let high = self.parameters.clamp(low, 3);
        low + pick(high - low + 1)
    }
}

/// A name a call can be written with: letters, digits and `_`, not starting
/// with a digit.
fn callable(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// A function row the generator leaves out: a deprecated alias, a function of one dialect only
/// (it has a profile) or one whose name a call cannot be written with.
fn left_out(deprecated: bool, profile: bool, name: &str) -> bool {
    deprecated || profile || !callable(name)
}

/// KQL's catalog, as far as the generator reads it.
#[derive(Debug)]
pub struct Kql {
    /// The scalar functions.
    pub scalars: Vec<Function>,
    /// The aggregate functions (`summarize` takes them).
    pub aggregates: Vec<Function>,
    /// The scalar operators' spellings (`==`, `contains`, `has_any`, ...).
    pub scalar_operators: Vec<String>,
    /// Table names of the Sentinel and the Defender catalogs.
    pub tables: Vec<String>,
}

/// The KQL catalog: the rows of `opentide_kql::Catalog` for the Sentinel
/// dialect (functions, scalar operators, tables), with the Defender dialect's
/// tables added. A deprecated alias and a function of one dialect only are left out.
pub fn kql() -> &'static Kql {
    static CATALOG: OnceLock<Kql> = OnceLock::new();
    CATALOG.get_or_init(|| {
        let sentinel = opentide_kql::Catalog::cached(opentide_kql::Dialect::Sentinel);
        let defender = opentide_kql::Catalog::cached(opentide_kql::Dialect::Defender);
        let mut tables: Vec<String> = sentinel
            .tables
            .iter()
            .chain(&defender.tables)
            .map(|t| t.name.clone())
            .filter(|name| callable(name))
            .collect();
        tables.sort();
        tables.dedup();
        let mut scalars = Vec::new();
        let mut aggregates = Vec::new();
        for row in &sentinel.functions {
            if left_out(row.deprecated.is_some(), row.profile.is_some(), &row.name) {
                continue;
            }
            let function = Function {
                required: row.parameters.iter().filter(|p| p.required).count(),
                parameters: row.parameters.len(),
                name: row.name.clone(),
            };
            match row.kind.as_deref() {
                Some("aggregate") => aggregates.push(function),
                _ => scalars.push(function),
            }
        }
        let scalar_operators = sentinel
            .scalar_operators
            .iter()
            .filter(|o| o.deprecated.is_none())
            .map(|o| o.name.clone())
            .filter(|name| name != "not()" && name != "matches regex")
            .collect();
        Kql {
            scalars,
            aggregates,
            scalar_operators,
            tables,
        }
    })
}

/// A command of SPL's catalog.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Command {
    /// The name, as written after a `|`.
    pub name: String,
    /// `generating`, `streaming`, `transforming`, `reporting`, ...
    pub kind: String,
}

/// SPL's catalog, as far as the generator reads it.
#[derive(Debug)]
pub struct Spl {
    /// The commands.
    pub commands: Vec<Command>,
    /// The aggregate functions (`stats`, `chart`, `timechart` take them).
    pub aggregates: Vec<Function>,
    /// The eval functions.
    pub evals: Vec<Function>,
    /// Field names of the catalog (`src_ip`, `user`, ...), plain words.
    pub fields: Vec<String>,
}

/// The number of parameters a signature (`if(X,Y,Z)`, `count`,
/// `case(X1,Y1,...)`) names: the arguments between its outer parentheses, 3 for a
/// variadic one, and what is required, which is all of them unless a bracket or
/// `...` makes some optional.
fn parameters(signature: &str) -> (usize, usize) {
    let Some(open) = signature.find('(') else {
        return (0, 0);
    };
    let inner = signature
        .get(open + 1..signature.rfind(')').unwrap_or(signature.len()))
        .unwrap_or_default()
        .trim();
    if inner.is_empty() {
        return (0, 0);
    }
    let variadic = inner.contains("...");
    let total = inner
        .split(',')
        .filter(|part| !part.trim().is_empty())
        .count();
    let optional = inner.matches('[').count();
    let required = total.saturating_sub(optional);
    (required, if variadic { total.max(3) } else { total })
}

/// The SPL catalog.
pub fn spl() -> &'static Spl {
    static CATALOG: OnceLock<Spl> = OnceLock::new();
    CATALOG.get_or_init(|| {
        let engine = opentide_spl::Catalog::cached();
        let commands = engine
            .commands
            .iter()
            .filter(|c| callable(&c.name))
            .map(|c| Command {
                name: c.name.clone(),
                kind: c.kind.clone(),
            })
            .collect();
        let mut aggregates = Vec::new();
        let mut evals = Vec::new();
        for row in &engine.functions {
            if !callable(&row.name) {
                continue;
            }
            let (required, taken) = row.signature.as_deref().map_or((0, 1), parameters);
            let function = Function {
                name: row.name.clone(),
                required,
                parameters: taken,
            };
            match row.kind.as_deref() {
                Some("aggregate") => aggregates.push(function),
                Some("eval") => evals.push(function),
                _ => {}
            }
        }
        let fields = engine
            .fields
            .iter()
            .map(|f| f.name.clone())
            .filter(|name| callable(name))
            .collect();
        Spl {
            commands,
            aggregates,
            evals,
            fields,
        }
    })
}

/// An ES|QL command or function and the release lines that accept it, as the
/// engine's catalog records them: what the Elastic stack setting (#2768) gates.
#[derive(Debug, Clone)]
pub struct Gated {
    /// The name, as written; for a function its arity too.
    pub function: Function,
    /// The lines that accept it; `None` when the catalog records none.
    pub available: Option<opentide_esql::Availability>,
}

impl Gated {
    /// Whether a query on `stack` may use it: always when there is no stack
    /// (the whole supported range is drawn from), else when the catalog's
    /// lines for the name include the stack's.
    #[must_use]
    pub fn on(&self, stack: Option<opentide_esql::StackTarget>) -> bool {
        match (self.available, stack) {
            (Some(lines), Some(stack)) => lines.on(stack),
            _ => true,
        }
    }
}

/// ES|QL's catalog, as far as the generator reads it: from
/// `opentide_esql::Catalog`, with the lines each row is available on.
#[derive(Debug)]
pub struct Esql {
    /// Scalar functions (`abs`, `concat`, ...), without aliases.
    pub scalars: Vec<Gated>,
    /// Aggregates of `STATS` (`count`, `avg`, `values`, ...).
    pub aggregates: Vec<Gated>,
    /// Grouping functions (`bucket`, `categorize`, ...).
    pub groupings: Vec<Gated>,
    /// Time-series aggregates (`rate`, `increase`, ...).
    pub time_series: Vec<Gated>,
    /// The processing and source commands by name (a name of one word).
    pub commands: Vec<Gated>,
    /// The types a `::type` cast names.
    pub casts: Vec<String>,
}

/// The ES|QL catalog.
pub fn esql() -> &'static Esql {
    static CATALOG: OnceLock<Esql> = OnceLock::new();
    CATALOG.get_or_init(|| {
        let engine = opentide_esql::Catalog::cached();
        let mut out = Esql {
            scalars: Vec::new(),
            aggregates: Vec::new(),
            groupings: Vec::new(),
            time_series: Vec::new(),
            commands: Vec::new(),
            casts: engine
                .types
                .iter()
                .map(|t| t.name.clone())
                .filter(|name| callable(name))
                .collect(),
        };
        for row in &engine.functions {
            if row.snapshot_only || !callable(&row.name) {
                continue;
            }
            let gated = Gated {
                function: Function {
                    name: row.name.clone(),
                    required: row.parameters.iter().filter(|p| p.required).count(),
                    parameters: row.parameters.len(),
                },
                available: row.availability(),
            };
            match row.kind.as_str() {
                "agg" => out.aggregates.push(gated),
                "grouping" => out.groupings.push(gated),
                "time_series_agg" => out.time_series.push(gated),
                _ => out.scalars.push(gated),
            }
        }
        for row in &engine.commands {
            if row.alias_of.is_some() || row.kind == "directive" || !callable(&row.name) {
                continue;
            }
            out.commands.push(Gated {
                function: Function {
                    name: row.name.clone(),
                    required: 0,
                    parameters: 0,
                },
                available: row.availability(),
            });
        }
        out
    })
}

/// EQL's catalog, as far as the generator reads it.
#[derive(Debug)]
pub struct Eql {
    /// The functions, with the argument counts the registry accepts; a
    /// function with no upper bound takes 3 (`parameters`).
    pub functions: Vec<EqlFunction>,
    /// The pipes' names (`head`, `tail`).
    pub pipes: Vec<String>,
}

/// A function of EQL's catalog.
#[derive(Debug, Clone)]
pub struct EqlFunction {
    /// The name, as written (a case-insensitive one may take a `~`).
    pub name: String,
    /// Whether the registry has a `name~` form too.
    pub case_insensitive: bool,
    /// Fewest arguments.
    pub min: usize,
    /// Most arguments, or 3 when unbounded.
    pub max: usize,
}

/// The EQL catalog.
pub fn eql() -> &'static Eql {
    static CATALOG: OnceLock<Eql> = OnceLock::new();
    CATALOG.get_or_init(|| {
        let engine = opentide_eql::Catalog::cached();
        Eql {
            functions: engine
                .functions
                .iter()
                .filter(|f| callable(&f.name))
                .map(|f| EqlFunction {
                    name: f.name.clone(),
                    case_insensitive: f.case_insensitive,
                    min: f.min_args.min(3),
                    max: f.max_args.unwrap_or(3).clamp(f.min_args.min(3), 3),
                })
                .collect(),
            pipes: engine.pipes.iter().map(|p| p.name.clone()).collect(),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_row_is_left_out_for_each_reason_alone() {
        assert!(!left_out(false, false, "ago"));
        assert!(left_out(true, false, "ago"));
        assert!(left_out(false, true, "ago"));
        assert!(left_out(false, false, "a-b"));
        assert!(left_out(false, false, ""));
        assert!(left_out(true, true, "1x"));
    }

    #[test]
    fn a_callable_name_is_letters_digits_and_underscores_not_starting_with_a_digit() {
        assert!(callable("ago"));
        assert!(callable("_x"));
        assert!(callable("a_1"));
        assert!(callable("A9"));
        assert!(!callable("1a"));
        assert!(!callable("a-b"));
        assert!(!callable("a.b"));
        assert!(!callable(""));
    }

    #[test]
    fn the_kql_catalog_has_what_the_generator_reads() {
        let catalog = kql();
        assert!(catalog.scalars.len() > 300, "{}", catalog.scalars.len());
        assert!(
            catalog.aggregates.len() > 40,
            "{}",
            catalog.aggregates.len()
        );
        assert!(catalog.scalar_operators.iter().any(|o| o == "contains"));
        assert!(catalog.tables.len() > 50, "{}", catalog.tables.len());
        assert!(catalog.aggregates.iter().any(|f| f.name == "arg_max"));
        assert!(catalog.aggregates.iter().any(|f| f.name == "count"));
    }

    #[test]
    fn the_spl_catalog_has_what_the_generator_reads() {
        let catalog = spl();
        assert!(catalog.commands.len() > 100);
        assert!(catalog.commands.iter().any(|c| c.name == "stats"));
        assert!(catalog.aggregates.iter().any(|f| f.name == "count"));
        assert!(catalog.evals.iter().any(|f| f.name == "if"));
        assert!(!catalog.fields.is_empty());
    }

    #[test]
    fn a_callable_name_starts_with_a_letter_and_holds_only_word_characters() {
        assert!(callable("arg_max"));
        assert!(callable("_x9"));
        // The start alone is wrong.
        assert!(!callable("9lives"));
        assert!(!callable(""));
        // The rest alone is wrong.
        assert!(!callable("a-b"));
        assert!(!callable("a b"));
    }

    #[test]
    fn a_signature_gives_its_parameters() {
        assert_eq!(parameters("if(X,Y,Z)"), (3, 3));
        assert_eq!(parameters("count()"), (0, 0));
        assert_eq!(parameters("count"), (0, 0));
        assert_eq!(parameters("case(X1,Y1,...)"), (3, 3));
        assert_eq!(parameters("round(X [,Y])"), (1, 2));
    }

    #[test]
    fn an_arity_stays_between_what_is_required_and_three() {
        let f = Function {
            name: "f".into(),
            required: 2,
            parameters: 9,
        };
        assert_eq!(f.arity(|_| 0), 2);
        assert_eq!(f.arity(|n| n - 1), 3);
        let none = Function {
            name: "g".into(),
            required: 0,
            parameters: 0,
        };
        assert_eq!(none.arity(|n| n - 1), 0);
    }

    #[test]
    fn the_esql_catalog_has_what_the_generator_reads() {
        let catalog = esql();
        assert!(catalog.scalars.len() > 100, "{}", catalog.scalars.len());
        assert!(
            catalog
                .aggregates
                .iter()
                .any(|f| f.function.name == "count")
        );
        assert!(
            catalog
                .groupings
                .iter()
                .any(|f| f.function.name == "bucket")
        );
        assert!(!catalog.time_series.is_empty());
        assert!(catalog.commands.iter().any(|c| c.function.name == "where"));
        assert!(!catalog.casts.is_empty());
    }

    #[test]
    fn a_name_is_gated_by_the_stack_the_catalog_records_for_it() {
        let catalog = esql();
        let dedup = catalog
            .commands
            .iter()
            .find(|c| c.function.name == "dedup")
            .expect("dedup is in the catalog");
        let old = opentide_esql::StackTarget::parse("8.19");
        let new = opentide_esql::StackTarget::parse("9.6");
        assert!(!dedup.on(old), "dedup is 9.6 only");
        assert!(dedup.on(new));
        assert!(dedup.on(None), "no stack: everything");
        let eval = catalog
            .commands
            .iter()
            .find(|c| c.function.name == "eval")
            .expect("eval is in the catalog");
        assert!(eval.on(old) && eval.on(new));
    }

    #[test]
    fn the_eql_catalog_has_what_the_generator_reads() {
        let catalog = eql();
        assert!(catalog.functions.iter().any(|f| f.name == "length"));
        assert!(catalog.functions.iter().any(|f| f.name == "cidrMatch"));
        assert!(catalog.pipes.iter().any(|p| p == "head"));
        assert!(
            catalog
                .functions
                .iter()
                .all(|f| f.min <= f.max && f.max <= 3)
        );
    }
}
