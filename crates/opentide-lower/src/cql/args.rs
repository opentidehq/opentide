//! A call and its arguments, bound to the parameters of the catalogue.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_cql::catalog::{Catalog, Function};
use opentide_cql::{SyntaxKind, SyntaxNode};
use opentide_parse::ast::AstNode;

use super::text;

/// A value given to a parameter.
#[derive(Clone)]
pub(super) struct Arg {
    pub node: SyntaxNode,
    /// The expression it is, where it is one.
    pub expr: Option<ast::Expr>,
}

impl Arg {
    pub(super) fn new(node: SyntaxNode) -> Self {
        let expr = ast::Expr::cast(node.clone());
        Self { node, expr }
    }

    /// Where the query writes it.
    pub(super) fn at(&self) -> ByteSpan {
        text::span(&self.node)
    }

    /// The text of a literal or a bare name.
    pub(super) fn literal(&self, query: &str) -> Option<String> {
        match &self.expr {
            Some(expr) => text::literal(query, expr),
            None if self.node.kind() == SyntaxKind::ARGUMENT_NAME => {
                Some(text::unquote(text::text(query, &self.node)))
            }
            None => None,
        }
    }

    /// The elements of an array, or the value itself.
    pub(super) fn elements(&self) -> Vec<Arg> {
        let Some(ast::Expr::Array(array)) = &self.expr else {
            return vec![self.clone()];
        };
        array
            .array_elements()
            .map(|element| match element {
                ast::ArrayElement::AttributedExpr(of) => Arg::new(of.syntax().clone()),
                ast::ArrayElement::Assignment(of) => Arg::new(of.syntax().clone()),
            })
            .collect()
    }
}

/// A call as it is written, with what the catalogue says of its function.
pub(super) struct Call {
    /// The catalogue's name, or the one written.
    pub name: String,
    pub function: Option<&'static Function>,
    pub at: ByteSpan,
    /// Each value with the name of its parameter.
    pub args: Vec<(String, Arg)>,
    /// Whether an argument fits no parameter of the catalogue's.
    pub stray: bool,
    /// Whether a `!` stands before it.
    pub negated: bool,
}

impl Call {
    pub(super) fn read(query: &str, call: &ast::FunctionCall) -> Self {
        let written = call.name().map_or("", |n| text::text(query, n.syntax()));
        let function = Catalog::cached().function(written);
        let mut of = Self {
            name: function.map_or_else(|| written.to_owned(), |f| f.name.clone()),
            function,
            at: text::span(call.syntax()),
            args: Vec::new(),
            stray: false,
            negated: false,
        };
        let Some(list) = call.arguments() else {
            return of;
        };
        for argument in list.call_arguments() {
            match argument {
                ast::CallArgument::Argument(one) => {
                    if let Some(value) = one.value() {
                        of.unnamed(Arg::new(value.syntax().clone()));
                    }
                }
                ast::CallArgument::NamedArgument(one) => {
                    let name = one
                        .name()
                        .map(|n| text::unquote(text::text(query, n.syntax())))
                        .unwrap_or_default();
                    // `table` is another name of `file`, for a table the query
                    // defines.
                    let name = if name == "table" { "file" } else { &name };
                    let parameter = function.and_then(|f| {
                        f.parameters
                            .iter()
                            .find(|p| p.answers_to(name))
                            .map(|p| p.name.clone())
                    });
                    of.stray |= parameter.is_none();
                    if let Some(value) = one.value() {
                        of.args.push((
                            parameter.unwrap_or_else(|| name.to_owned()),
                            Arg::new(value.syntax().clone()),
                        ));
                    }
                }
            }
        }
        of
    }

    /// A function named without its parentheses, as `function=count` is.
    pub(super) fn bare(name: &str, at: ByteSpan) -> Self {
        let function = Catalog::cached().function(name);
        Self {
            name: function.map_or_else(|| name.to_owned(), |f| f.name.clone()),
            function,
            at,
            args: Vec::new(),
            stray: false,
            negated: false,
        }
    }

    /// An argument without a name.
    pub(super) fn unnamed(&mut self, value: Arg) {
        let parameter = self.function.and_then(Function::unnamed_parameter);
        self.stray |= parameter.is_none();
        let name = parameter.map(|p| p.name.clone()).unwrap_or_default();
        self.args.push((name, value));
    }

    /// The first value of a parameter.
    pub(super) fn get(&self, name: &str) -> Option<&Arg> {
        self.args.iter().find(|(n, _)| n == name).map(|(_, a)| a)
    }

    /// Every value of a parameter, an array being its elements.
    pub(super) fn all(&self, name: &str) -> Vec<Arg> {
        self.args
            .iter()
            .filter(|(n, _)| n == name)
            .flat_map(|(_, a)| a.elements())
            .collect()
    }

    /// Whether only these parameters are given, each once.
    pub(super) fn only(&self, names: &[&str]) -> bool {
        !self.stray
            && self.args.iter().enumerate().all(|(i, (name, _))| {
                names.contains(&name.as_str()) && !self.args[..i].iter().any(|(n, _)| n == name)
            })
    }

    /// The literal given to a parameter; `None` also where it is not one.
    pub(super) fn literal(&self, query: &str, name: &str) -> Option<String> {
        self.get(name).and_then(|a| a.literal(query))
    }

    /// A `true` or `false` parameter; `None` where something else is written.
    pub(super) fn flag(&self, query: &str, name: &str, default: bool) -> Option<bool> {
        match self.get(name) {
            None => Some(default),
            Some(a) => match a.literal(query)?.to_ascii_lowercase().as_str() {
                "true" => Some(true),
                "false" => Some(false),
                _ => None,
            },
        }
    }

    /// The column the result goes to: `as`, or the catalogue's default.
    pub(super) fn output(&self, query: &str) -> Option<String> {
        if self.get("as").is_some() {
            return self.literal(query, "as").filter(|name| !name.is_empty());
        }
        let function = self.function?;
        function
            .parameters
            .iter()
            .find(|p| p.name == "as")
            .and_then(|p| p.default.clone())
    }
}
