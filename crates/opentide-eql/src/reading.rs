//! What a tree's nodes say, for the lowering to the detection MIR (`opentide-lower`): the
//! same readings the checks make.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;

use crate::syntax::{SyntaxKind as K, SyntaxNode};

/// Where a node is, without the space and comments around it.
#[must_use]
pub fn span(node: &SyntaxNode) -> ByteSpan {
    crate::nav::span(node)
}

/// The value of a string literal; `None` for a form the lexer rejects.
#[must_use]
pub fn string_value(raw: &str) -> Option<String> {
    crate::regex::string_value(raw)
}

/// The name of a field, and whether it is an optional one (`?user.id`). `None`
/// where it has an index (`args[0]`), which Elasticsearch refuses.
#[must_use]
pub fn field(node: &SyntaxNode, source: &str) -> Option<(String, bool)> {
    let mut name = String::new();
    let mut optional = false;
    for part in node.children() {
        match part.kind() {
            K::OPTIONAL_MARKER => optional = true,
            K::IDENTIFIER | K::QUOTED_IDENTIFIER => {
                if !name.is_empty() {
                    name.push('.');
                }
                let text = crate::nav::text(&part, source);
                let bare = text.strip_prefix('`').and_then(|t| t.strip_suffix('`'));
                name.push_str(&bare.map_or_else(|| text.to_owned(), |t| t.replace("``", "`")));
            }
            K::INDEX => return None,
            _ => {}
        }
    }
    (!name.is_empty()).then_some((name, optional))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn first(query: &str) -> Option<(String, bool)> {
        let root = SyntaxNode::new_root(crate::parser::parse(query).green);
        let field = root.descendants().find(|n| n.kind() == K::FIELD)?;
        super::field(&field, query)
    }

    #[test]
    fn a_field_has_its_name_without_its_marks() {
        let said = |name: &str, optional| Some((name.to_owned(), optional));
        assert_eq!(first("any where user.id == 1"), said("user.id", false));
        assert_eq!(first("any where ?user.id == 1"), said("user.id", true));
        assert_eq!(first("any where `a-b`.c == 1"), said("a-b.c", false));
        assert_eq!(first("any where args[0] == 1"), None);
    }

    #[test]
    fn a_string_literal_has_its_escapes_read() {
        assert_eq!(super::string_value(r#""a\tb""#).as_deref(), Some("a\tb"));
        assert_eq!(super::string_value(r#""a"#), None);
    }
}
