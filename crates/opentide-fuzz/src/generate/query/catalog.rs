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
            if row.deprecated.is_some() || row.profile.is_some() || !callable(&row.name) {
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

#[cfg(test)]
mod tests {
    use super::*;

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
}
