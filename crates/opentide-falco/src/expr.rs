//! libsinsp's filter AST (`userspace/libsinsp/filter/ast.h`) and its string
//! escaping (`escaping.cpp`), as the analysis reads a condition off the tree
//! (`crate::lower`, #1612): the expressions with their spans, libsinsp's
//! `as_string`, its refusal, and the operators, modifiers and transformers
//! its parser knows.

use std::fmt::Write as _;

/// Byte span `[start, end)` in the parsed text.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

/// libsinsp's filter AST (`filter/ast.h`), with spans.
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    And(Vec<Expr>, Span),
    Or(Vec<Expr>, Span),
    Not(Box<Expr>, Span),
    /// A bare name: a macro.
    Identifier(String, Span),
    /// A constant: a quoted string (unescaped), a bare string, a number, or a
    /// list name after a list operator.
    Value(String, Span),
    /// `(a, b, "c d")`, values unescaped, each with its span.
    List(Vec<(String, Span)>, Span),
    /// A transformer's `( ... )` argument (`join(",", (a.b, "x"))`).
    TransformerList(Vec<Expr>, Span),
    Field {
        name: String,
        arg: Option<String>,
        span: Span,
        name_span: Span,
    },
    Transformer {
        name: String,
        values: Vec<Expr>,
        arg: Option<String>,
        span: Span,
    },
    Unary {
        left: Box<Expr>,
        op: String,
        op_span: Span,
        span: Span,
    },
    Binary {
        left: Box<Expr>,
        op: String,
        op_span: Span,
        right: Box<Expr>,
        span: Span,
    },
}

impl Expr {
    pub fn span(&self) -> Span {
        match self {
            Expr::And(_, s)
            | Expr::Or(_, s)
            | Expr::Not(_, s)
            | Expr::Identifier(_, s)
            | Expr::Value(_, s)
            | Expr::List(_, s)
            | Expr::TransformerList(_, s) => *s,
            Expr::Field { span, .. }
            | Expr::Transformer { span, .. }
            | Expr::Unary { span, .. }
            | Expr::Binary { span, .. } => *span,
        }
    }

    /// `self` with every span passed through `f`.
    #[must_use]
    pub fn map_spans(&self, f: &dyn Fn(Span) -> Span) -> Expr {
        let all = |c: &[Expr]| c.iter().map(|e| e.map_spans(f)).collect();
        match self {
            Expr::And(c, s) => Expr::And(all(c), f(*s)),
            Expr::Or(c, s) => Expr::Or(all(c), f(*s)),
            Expr::Not(c, s) => Expr::Not(Box::new(c.map_spans(f)), f(*s)),
            Expr::Identifier(n, s) => Expr::Identifier(n.clone(), f(*s)),
            Expr::Value(v, s) => Expr::Value(v.clone(), f(*s)),
            Expr::List(values, s) => Expr::List(
                values.iter().map(|(v, s)| (v.clone(), f(*s))).collect(),
                f(*s),
            ),
            Expr::TransformerList(c, s) => Expr::TransformerList(all(c), f(*s)),
            Expr::Field {
                name,
                arg,
                span,
                name_span,
            } => Expr::Field {
                name: name.clone(),
                arg: arg.clone(),
                span: f(*span),
                name_span: f(*name_span),
            },
            Expr::Transformer {
                name,
                values,
                arg,
                span,
            } => Expr::Transformer {
                name: name.clone(),
                values: all(values),
                arg: arg.clone(),
                span: f(*span),
            },
            Expr::Unary {
                left,
                op,
                op_span,
                span,
            } => Expr::Unary {
                left: Box::new(left.map_spans(f)),
                op: op.clone(),
                op_span: f(*op_span),
                span: f(*span),
            },
            Expr::Binary {
                left,
                op,
                op_span,
                right,
                span,
            } => Expr::Binary {
                left: Box::new(left.map_spans(f)),
                op: op.clone(),
                op_span: f(*op_span),
                right: Box::new(right.map_spans(f)),
                span: f(*span),
            },
        }
    }

    /// libsinsp's `ast::as_string`.
    pub fn as_string(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Expr::And(children, _) | Expr::Or(children, _) => {
                let op = if matches!(self, Expr::And(..)) {
                    "and"
                } else {
                    "or"
                };
                out.push('(');
                for (i, c) in children.iter().enumerate() {
                    if i > 0 {
                        let _ = write!(out, " {op} ");
                    }
                    c.write(out);
                }
                out.push(')');
            }
            Expr::Not(child, _) => {
                out.push_str("not ");
                child.write(out);
            }
            Expr::Identifier(name, _) => out.push_str(name),
            Expr::Value(v, _) => out.push_str(&escape_str(v)),
            Expr::List(values, _) => {
                out.push('(');
                for (i, (v, _)) in values.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&escape_str(v));
                }
                out.push(')');
            }
            Expr::TransformerList(children, _) => {
                out.push('(');
                for (i, c) in children.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    c.write(out);
                }
                out.push(')');
            }
            Expr::Field { name, arg, .. } => {
                out.push_str(name);
                write_arg(out, arg.as_deref());
            }
            Expr::Transformer {
                name, values, arg, ..
            } => {
                out.push_str(name);
                out.push('(');
                for (i, c) in values.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    c.write(out);
                }
                out.push(')');
                write_arg(out, arg.as_deref());
            }
            Expr::Unary { left, op, .. } => {
                left.write(out);
                out.push(' ');
                out.push_str(op);
            }
            Expr::Binary {
                left, op, right, ..
            } => {
                left.write(out);
                let _ = write!(out, " {op} ");
                right.write(out);
            }
        }
    }
}

fn write_arg(out: &mut String, arg: Option<&str>) {
    match arg {
        None => {}
        Some("") => out.push_str("[\"\"]"),
        Some(a) => {
            out.push('[');
            out.push_str(&escape_str(a));
            out.push(']');
        }
    }
}

/// libsinsp's `escape_str` (`filter/escaping.cpp`).
pub fn escape_str(s: &str) -> String {
    let mut res = String::new();
    let mut escape = false;
    for c in s.chars() {
        match c {
            '\u{8}' => res.push_str("\\b"),
            '\u{c}' => res.push_str("\\f"),
            '\n' => res.push_str("\\n"),
            '\r' => res.push_str("\\r"),
            '\t' => res.push_str("\\t"),
            ' ' | '=' | '\'' | '\0' => res.push(c),
            '\\' => res.push_str("\\\\"),
            '"' => res.push_str("\\\""),
            _ => {
                res.push(c);
                continue;
            }
        }
        escape = true;
    }
    if escape { format!("\"{res}\"") } else { res }
}

/// libsinsp's `unescape_str`: *quoted* still carries its delimiters.
pub fn unescape_str(quoted: &[u8]) -> Result<Vec<u8>, String> {
    let mut res = Vec::new();
    let len = quoted.len().saturating_sub(1);
    let mut escaped = false;
    let mut i = 1;
    while i < len {
        let c = quoted[i];
        if !escaped {
            if c == b'\\' {
                escaped = true;
            } else {
                res.push(c);
            }
            i += 1;
            continue;
        }
        match c {
            b'b' => res.push(8),
            b'f' => res.push(12),
            b'n' => res.push(b'\n'),
            b'r' => res.push(b'\r'),
            b't' => res.push(b'\t'),
            // libs maps `\ ` to a backslash: a fallthrough kept for old rules.
            b' ' | b'\\' => res.push(b'\\'),
            b'/' => res.push(b'/'),
            b'"' => {
                if quoted[0] != c {
                    return Err("invalid \\\" escape in '-quoted string".into());
                }
                res.push(b'"');
            }
            b'\'' => {
                if quoted[0] != c {
                    return Err("invalid \\' escape in \"-quoted string".into());
                }
                res.push(b'\'');
            }
            b'x' => {
                if i + 2 >= len {
                    return Err("truncated hex char escape sequence".into());
                }
                let hex = &quoted[i + 1..i + 3];
                let parsed = std::str::from_utf8(hex)
                    .ok()
                    .filter(|h| h.bytes().all(|b| b.is_ascii_hexdigit()))
                    .and_then(|h| u8::from_str_radix(h, 16).ok());
                match parsed {
                    Some(b) => res.push(b),
                    None => {
                        return Err(format!(
                            "invalid hex char escape sequence: {}",
                            String::from_utf8_lossy(hex)
                        ));
                    }
                }
                i += 2;
            }
            other => {
                return Err(format!(
                    "unsupported string escape sequence: \\{}",
                    other as char
                ));
            }
        }
        escaped = false;
        i += 1;
    }
    Ok(res)
}

/// libsinsp's refusal of a text: its message and the cursor where it
/// stopped, as the tree records it (`cst::Refusal`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub offset: usize,
}

/// The operators libsinsp's parser recognises (`parser::supported_operators`).
pub const OPERATORS: &[&str] = &[
    "exists",
    "<=",
    "<",
    ">=",
    ">",
    "==",
    "=",
    "!=",
    "glob",
    "iglob",
    "contains",
    "icontains",
    "bcontains",
    "startswith",
    "bstartswith",
    "endswith",
    "regex",
    "intersects",
    "in",
    "pmatch",
];
/// The list operators (`supported_operators(true)`).
pub const LIST_OPERATORS: &[&str] = &["intersects", "in", "pmatch"];
/// String operator modifiers.
pub const MODIFIERS: &[&str] = &["oneof", "anyof", "allof"];
/// Field transformers (`supported_field_transformers(false)`).
pub const TRANSFORMERS: &[&str] = &[
    "tolower", "toupper", "b64", "basename", "len", "join", "concat", "getopt",
];
