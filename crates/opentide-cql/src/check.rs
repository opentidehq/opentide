//! Checks on a parsed CQL query that the grammar cannot make: functions and
//! their arguments against the catalog, regex flags, string escapes, where free
//! text and `<=>` may appear, Falcon event names, and the Next-Gen SIEM
//! correlation-rule rules. Every check reads the tree only; none guesses at a
//! tenant's fields, saved searches, lookup files or repositories. A node's
//! children are read through the typed AST of `cql.ungram` ([`crate::ast`]).

use crate::ast;
use crate::catalog::{Catalog, Function, Parameter};
use crate::cps::Schema;
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode, SyntaxToken};
use crate::{Profile, range, text};
use opentide_core::{Diagnostic, codes};
use opentide_parse::SyntaxError;
use opentide_parse::ast::AstNode;
#[cfg(verus_keep_ghost)]
use opentide_spec::{backslashes_before, lead_width, starts_escape};
use rowan::WalkEvent;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Regex flags CQL accepts (`d` dot-all, `g`, `i`, `m`, `F` regex engine v2).
pub const REGEX_FLAGS: &str = "dgimF";

/// Every escape `string` warns about in a string's text `raw`, in order: the
/// `\`'s byte and the end of the character after it.
///
/// Proved (#2926): each `(i, end)` is an `i` that `bad_escape_at` holds of,
/// and `end` is past the whole escaped character (`i + 1` and the width its
/// lead byte gives, `opentide_spec::lead_width`), inside the text; both
/// ends are char boundaries, so the warning's span never splits a
/// character; every such `i` is there, each once. One pass; no index is out
/// of bounds.
#[expect(
    clippy::needless_else,
    reason = "the proof block in the empty branch is the proof of that branch"
)]
#[verus_spec(r =>
    ensures
        forall|k: int|
            0 <= k < r@.len() ==> {
                let (i, end) = #[trigger] r@[k];
                &&& bad_escape_at(raw.spec_bytes(), i as int)
                &&& end == i + 1 + lead_width(raw.spec_bytes()[i + 1])
                &&& end <= raw.spec_bytes().len()
                &&& vstd::utf8::is_char_boundary(raw.spec_bytes(), i as int)
                &&& vstd::utf8::is_char_boundary(raw.spec_bytes(), end as int)
            },
        forall|k: int, l: int|
            #![trigger r@[k], r@[l]]
            0 <= k < l < r@.len() ==> r@[k].0 < r@[l].0,
        forall|j: int|
            bad_escape_at(raw.spec_bytes(), j) ==> exists|k: int|
                0 <= k < r@.len() && (#[trigger] r@[k]).0 == j,
)]
pub(crate) fn bad_escapes(raw: &str) -> Vec<(usize, usize)> {
    let b = raw.as_bytes();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
    }
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    // Whether byte `i` is escaped: an odd run of backslashes before it.
    let mut odd = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == raw.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            i <= b@.len(),
            odd == (backslashes_before(b@, i as int) % 2 == 1),
            forall|k: int|
                0 <= k < r@.len() ==> {
                    let (s, end) = #[trigger] r@[k];
                    &&& bad_escape_at(b@, s as int)
                    &&& s < i
                    &&& end == s + 1 + lead_width(b@[s + 1])
                    &&& end <= b@.len()
                    &&& vstd::utf8::is_char_boundary(b@, s as int)
                    &&& vstd::utf8::is_char_boundary(b@, end as int)
                },
            forall|k: int, l: int|
            #![trigger r@[k], r@[l]]
            0 <= k < l < r@.len() ==> r@[k].0 < r@[l].0,
            forall|j: int|
                0 <= j < i && bad_escape_at(b@, j) ==> exists|k: int|
                    0 <= k < r@.len() && (#[trigger] r@[k]).0 == j,
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let slash = b[i] == b'\\';
        if slash && !odd && b.len() - i >= 2 && !is_escape_ok(b[i + 1]) {
            proof! {
                opentide_spec::lemma_ascii_char(b@, i as int);
                opentide_spec::lemma_char_end(b@, i + 1);
            }
            let lead = b[i + 1];
            let width: usize = if lead < 0x80 {
                1
            } else if lead < 0xe0 {
                2
            } else if lead < 0xf0 {
                3
            } else {
                4
            };
            proof_decl! { let ghost prev = r@; }
            r.push((i, i + 1 + width));
            proof! {
                assert(r@[prev.len() as int] == (i, (i + 1 + width) as usize));
                assert forall|j: int| 0 <= j <= i && bad_escape_at(b@, j) implies exists|k: int|
                    0 <= k < r@.len() && (#[trigger] r@[k]).0 == j by {
                    if j < i {
                        let k = choose|k: int| 0 <= k < prev.len() && (#[trigger] prev[k]).0 == j;
                        assert(r@[k] == prev[k]);
                    } else {
                        assert(r@[prev.len() as int].0 == j);
                    }
                }
            }
        } else {
            proof! {
                assert(!bad_escape_at(b@, i as int));
            }
        }
        proof! {
            assert(slash ==> backslashes_before(b@, i + 1) == backslashes_before(b@, i as int) + 1);
            assert(!slash ==> backslashes_before(b@, i + 1) == 0);
        }
        odd = slash && !odd;
        i += 1;
    }
    r
}

/// `escape_ok`, as code.
#[verus_spec(r => ensures r == escape_ok(c))]
fn is_escape_ok(c: u8) -> bool {
    c == b'"'
        || c == b'\\'
        || c == b'n'
        || c == b't'
        || c == b'u'
        || c == b'x'
        || c == b'\n'
        || c == b'\r'
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The bytes a `\` takes in a string without a warning: the escapes
/// CrowdStrike documents, `\"`, `\\`, `\n` (the grammar subset), `\t` and
/// `\uXXXX` (createEvents()), and `\xHH`, which the stripAnsiCodes() example
/// relies on (`"\x1b[93;41mColor"` becomes `Color`); and a line break, which
/// a backslash may end a line of a string that spans lines with.
pub(crate) open spec fn escape_ok(c: u8) -> bool {
    c == 0x22u8 || c == 0x5cu8 || c == 0x6eu8 || c == 0x74u8 || c == 0x75u8 || c == 0x78u8
        || c == 0x0au8 || c == 0x0du8
}

/// The escape `string` warns about at byte `i` of a string's text: a `\`
/// that starts an escape (`opentide_spec::starts_escape`, the escapes read
/// as pairs from the start), with a byte after it that `escape_ok` refuses.
pub(crate) open spec fn bad_escape_at(b: Seq<u8>, i: int) -> bool {
    starts_escape(b, i) && i + 1 < b.len() && !escape_ok(b[i + 1])
}

} // verus!

#[cfg(test)]
pub(crate) fn diagnostics(
    root: &SyntaxNode,
    errors: &[SyntaxError],
    source: &str,
    ctx: Profile,
) -> Vec<Diagnostic> {
    diagnostics_with(root, errors, source, ctx, |_| {})
}

/// The checks' diagnostics, handing every token to `token` in document order from
/// the same walk: the highlight reads them there, not in a walk of its own
/// (ADR 0014 §5a).
pub(crate) fn diagnostics_with(
    root: &SyntaxNode,
    errors: &[SyntaxError],
    source: &str,
    ctx: Profile,
    token: impl FnMut(&SyntaxToken),
) -> Vec<Diagnostic> {
    let catalog = Catalog::cached();
    let broken = Broken::new(errors);
    let mut out = Vec::new();
    let mut correlation = Correlation::default();
    let mut schema = Schema::new(source);
    // Checks that look upward read `ancestors` and `above`: a scan of
    // `ancestors` at every node makes a deeply nested query quadratic.
    let checks = |node: &SyntaxNode, ancestors: &[SyntaxNode], above: Above| {
        if ctx.correlation_rule {
            correlation.see(node, above, source, catalog);
        }
        const CHECKED: &[K] = &[
            K::FUNCTION_CALL,
            K::REGEX,
            K::STRING,
            K::LINK_CONSTRAINT,
            K::FIELD_FILTER,
            K::OR_FILTER,
        ];
        // Inside a syntax error the tree is a guess: its first error is the
        // finding, not what the guess looks like. An `ERROR` node's checked
        // descendants are inside a broken node, so `Broken` finds them too
        // (`a_checked_node_under_an_error_node_is_broken`).
        let reads = schema.reads(node.kind());
        if (CHECKED.contains(&node.kind()) || reads) && broken.contains(node) {
            return;
        }
        if reads {
            schema.see(node, ancestors, above.negations, source, catalog);
        } else {
            schema.see_name(node, source, |n| broken.contains(n));
        }
        match node.kind() {
            K::FUNCTION_CALL => with_ast(node, |call| {
                function_call(&call, ancestors, above, source, catalog, &mut out);
            }),
            K::REGEX => with_ast(node, |n| regex(&n, source, &mut out)),
            K::STRING => string(node, ancestors, source, &mut out),
            K::LINK_CONSTRAINT => link_constraint(node, above, source, &mut out),
            K::FIELD_FILTER => with_ast(node, |n| event_name(&n, source, catalog, &mut out)),
            K::OR_FILTER => with_ast(node, |n| regex_group_under_or(&n, source, &mut out)),
            _ => {}
        }
    };
    walk_with_above(root, source, catalog, checks, token);
    // Step order is only known in a tree without errors: after recovery the
    // text past a syntax error is a guess at steps, not what was written.
    if errors.is_empty() {
        free_text_after_aggregate(root, source, catalog, &mut out);
    }
    if ctx.correlation_rule {
        correlation.report(source, &mut out);
    }
    schema.report(source, catalog, &mut out);
    out
}

/// Runs `check` on `node` as the typed node `N`.
fn with_ast<N: AstNode<Language = Lang>>(node: &SyntaxNode, check: impl FnOnce(N)) {
    if let Some(n) = N::cast(node.clone()) {
        check(n);
    }
}

/// Where the parse errors are, to find the nodes they break. tree-sitter wrapped a broken
/// construct in an ERROR node, or gave a finished one a MISSING closer and checked it still;
/// the rowan tree keeps the construct and records the fault as a gap, often at the
/// construct's end (`foo((` before a `|` is a call with an expression and two `)` missing at
/// its end). Both lists are sorted offsets.
struct Broken {
    /// Where each error is.
    any: Vec<u32>,
    /// Where an error says what was expected: the construct that ends there was not
    /// finished. (A `missing` closer alone leaves it whole, as tree-sitter's MISSING node did:
    /// `rdns(field=ip` is still a call to a removed function. An `unexpected` token after a
    /// node is not the node's fault.)
    unfinished: Vec<u32>,
}

impl Broken {
    fn new(errors: &[SyntaxError]) -> Self {
        let at = |e: &SyntaxError| u32::from(e.gap.start());
        let mut any: Vec<u32> = errors.iter().map(at).collect();
        let mut unfinished: Vec<u32> = errors.iter().filter(|e| e.says_expected).map(at).collect();
        any.sort_unstable();
        unfinished.sort_unstable();
        Self { any, unfinished }
    }

    /// Whether a parse error is inside `node`, or one at its end says it was not finished.
    /// Two binary searches: no scan of the errors per node.
    fn contains(&self, node: &SyntaxNode) -> bool {
        let r = node.text_range();
        let (start, end) = (u32::from(r.start()), u32::from(r.end()));
        let first_after = |v: &[u32]| v.get(v.partition_point(|&o| o <= start)).copied();
        first_after(&self.any).is_some_and(|o| o < end)
            || first_after(&self.unfinished).is_some_and(|o| o <= end)
    }
}

/// What the ancestors of a node add up to, so that no check scans them: one
/// scan per node is quadratic in the nesting depth (`groupBy(a, function=`
/// 3000 times). Indexes are into the `ancestors` slice.
#[derive(Debug, Clone, Copy, Default)]
struct Above {
    /// The nearest enclosing `function_call`.
    call: Option<usize>,
    /// The nearest enclosing `correlate()` call.
    correlate: Option<usize>,
    /// An ancestor is a `correlate()` call or a call to an aggregate.
    correlate_or_aggregate: bool,
    /// How many ancestors are a `not` filter or a negated call (`!f()`).
    negations: usize,
}

/// Every node in pre-order with its ancestors (root first) and [`Above`] for
/// them, iteratively: each ancestor is summarised once, when the walk enters
/// its children.
fn walk_with_above(
    root: &SyntaxNode,
    source: &str,
    catalog: &Catalog,
    mut f: impl FnMut(&SyntaxNode, &[SyntaxNode], Above),
    mut token: impl FnMut(&SyntaxToken),
) {
    let mut ancestors: Vec<SyntaxNode> = Vec::new();
    // `summary[i]` covers `ancestors[..=i]`.
    let mut summary: Vec<Above> = Vec::new();
    for event in root.preorder_with_tokens() {
        count_visit();
        match event {
            WalkEvent::Enter(rowan::NodeOrToken::Token(t)) => token(&t),
            WalkEvent::Leave(rowan::NodeOrToken::Token(_)) => {}
            WalkEvent::Enter(rowan::NodeOrToken::Node(node)) => {
                let prev = summary.last().copied().unwrap_or_default();
                f(&node, &ancestors, prev);
                let i = ancestors.len();
                let call = ast::FunctionCall::cast(node.clone());
                let correlate = call.as_ref().is_some_and(|c| is_correlate(c, source));
                let aggregate = call.as_ref().is_some_and(|c| {
                    catalog
                        .function(call_name(c, source))
                        .is_some_and(|f| f.aggregate)
                });
                summary.push(Above {
                    call: if call.is_some() { Some(i) } else { prev.call },
                    correlate: if correlate { Some(i) } else { prev.correlate },
                    correlate_or_aggregate: prev.correlate_or_aggregate || correlate || aggregate,
                    negations: prev.negations
                        + usize::from(matches!(
                            node.kind(),
                            K::NOT_FILTER | K::NEGATED_FUNCTION_CALL
                        )),
                });
                ancestors.push(node);
            }
            WalkEvent::Leave(rowan::NodeOrToken::Node(_)) => {
                ancestors.pop();
                summary.pop();
            }
        }
    }
}

/// The name a call is written with (`groupBy`, `array:filter`).
pub(crate) fn call_name<'s>(call: &ast::FunctionCall, source: &'s str) -> &'s str {
    call.name().map_or("", |n| text(n.syntax(), source))
}

/// The arguments of a call: `(name node, value node)`, the name absent when
/// the argument has none.
pub(crate) fn call_arguments(
    call: &ast::FunctionCall,
) -> Vec<(Option<SyntaxNode>, Option<SyntaxNode>)> {
    let Some(list) = call.arguments() else {
        return Vec::new();
    };
    list.call_arguments()
        .map(|arg| match arg {
            ast::CallArgument::NamedArgument(arg) => (
                arg.name().map(|n| n.syntax().clone()),
                arg.value().map(|v| v.syntax().clone()),
            ),
            ast::CallArgument::Argument(arg) => (None, arg.value().map(|v| v.syntax().clone())),
        })
        .collect()
}

/// An argument or parameter name, without the quotes of `"name"=...`.
pub(crate) fn name_text<'s>(node: &SyntaxNode, source: &'s str) -> &'s str {
    unquote(text(node, source))
}

pub(crate) fn unquote(s: &str) -> &str {
    s.strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(s)
}

/// The range of a call's name, or of the call when it has none.
fn name_range(call: &ast::FunctionCall, source: &str) -> opentide_core::Range {
    call.name().map_or_else(
        || range(source, call.syntax()),
        |n| range(source, n.syntax()),
    )
}

fn function_call(
    call: &ast::FunctionCall,
    ancestors: &[SyntaxNode],
    above: Above,
    source: &str,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) {
    let Some(name_node) = call.name() else {
        return;
    };
    let name = text(name_node.syntax(), source);
    // Computed only for a finding: a range counts lines from the start.
    let name_range = || range(source, name_node.syntax());
    let Some(function) = catalog.function(name) else {
        let mut d = Diagnostic::error(
            codes::CQL_UNKNOWN_FUNCTION,
            format!("unknown CQL function `{name}`"),
            name_range(),
        );
        if let Some(s) = catalog.suggest_function(name) {
            d = d.with_suggestion(s);
        }
        out.push(d);
        return;
    };
    if function.removed {
        let mut message = format!("`{}` was removed from CQL", function.name);
        if let Some(v) = &function.removed_in {
            message.push_str(&format!(" in {v}"));
        }
        let mut d = Diagnostic::error(codes::CQL_REMOVED_FUNCTION, message, name_range());
        if let Some(r) = &function.replacement {
            d = d.with_suggestion(r.clone());
        }
        out.push(d);
        return;
    }
    if function.deprecated {
        let mut message = format!("`{}` is deprecated", function.name);
        if let Some(note) = function
            .deprecated_note
            .as_deref()
            .filter(|n| !n.is_empty())
        {
            message.push_str(&format!(": {note}"));
        }
        out.push(Diagnostic::warning(
            codes::CQL_DEPRECATED_FUNCTION,
            message,
            name_range(),
        ));
    }
    placement(call, function, ancestors, above, source, out);
    let implied = implied_parameters(call, ancestors);
    arguments(call, function, implied, source, catalog, out);
}

/// Where a call may stand: correlate() not inside another function's
/// arguments (a defineTable() subquery runs on its own and may hold it), no
/// aggregate in correlate()'s queries (its `aggregation=` takes them), and no
/// aggregate as a `match` guard, which must be a filter.
fn placement(
    call: &ast::FunctionCall,
    function: &Function,
    ancestors: &[SyntaxNode],
    above: Above,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    if function.name == "correlate"
        && let Some(outer) = above
            .call
            .and_then(|i| ancestors.get(i))
            .and_then(|n| ast::FunctionCall::cast(n.clone()))
    {
        let outer_name = call_name(&outer, source);
        if !outer_name.eq_ignore_ascii_case("defineTable") {
            out.push(Diagnostic::error(
                codes::CQL_CORRELATE_PLACEMENT,
                format!("correlate() cannot be an argument of {outer_name}()"),
                name_range(call, source),
            ));
        }
    }
    if function.aggregate {
        // The nearest enclosing correlate(), and the argument of it we are in.
        if let Some(i) = above.correlate {
            let in_aggregation = ancestors
                .get(i + 2)
                .and_then(|arg| ast::NamedArgument::cast(arg.clone()))
                .and_then(|arg| arg.name())
                .is_some_and(|n| name_text(n.syntax(), source).eq_ignore_ascii_case("aggregation"));
            if !in_aggregation {
                out.push(Diagnostic::error(
                    codes::CQL_CORRELATE_PLACEMENT,
                    format!(
                        "correlate()'s queries take filters only, not the aggregate `{}`",
                        function.name
                    ),
                    name_range(call, source),
                ));
            }
        }
        let guard = ancestors
            .last()
            .and_then(|p| ast::MatchBranch::cast(p.clone()))
            .and_then(|branch| branch.guard())
            .is_some_and(|guard| guard.syntax() == call.syntax());
        if guard {
            out.push(Diagnostic::error(
                codes::CQL_MATCH_GUARD,
                format!(
                    "a match guard must be a filter, not the aggregate `{}`",
                    function.name
                ),
                name_range(call, source),
            ));
        }
    }
}

/// What the call's position supplies without an argument: `x =~ f()` gives
/// `field`, `x := f()` gives `as`, and a `match` guard gives `field`.
fn implied_parameters(call: &ast::FunctionCall, ancestors: &[SyntaxNode]) -> (bool, bool) {
    let mut up = ancestors.iter().rev();
    let mut parent = up.next();
    if parent.is_some_and(|p| p.kind() == K::NEGATED_FUNCTION_CALL) {
        parent = up.next();
    }
    let Some(parent) = parent else {
        return (false, false);
    };
    let field = matches!(parent.kind(), K::FIELD_SHORTHAND | K::MATCH_BRANCH);
    let assigned = ast::Assignment::cast(parent.clone())
        .and_then(|assignment| assignment.value())
        .is_some_and(|value| value.syntax() == call.syntax());
    (field, assigned)
}

/// How one argument resolved against the function's parameters.
enum Resolved<'a> {
    /// The argument is checked no further (an error was reported or it is
    /// folded into an earlier argument).
    Skip,
    /// The argument binds this parameter.
    Parameter(&'a Parameter),
}

fn arguments(
    call: &ast::FunctionCall,
    function: &Function,
    (implied_field, assigned): (bool, bool),
    source: &str,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) {
    // `eval(a = b)` and the like take field assignments, not parameters.
    if function.parameters.is_empty() {
        return;
    }
    let mut given: Vec<&str> = Vec::new();
    if implied_field {
        given.push("field");
    }
    let mut unnamed_seen = false;
    for (name_node, value) in call_arguments(call) {
        let resolved = match &name_node {
            Some(n) => named_parameter(function, n, assigned, source, catalog, out),
            None => unnamed_parameter(
                call,
                function,
                value.as_ref(),
                &given,
                &mut unnamed_seen,
                source,
                out,
            ),
        };
        let Resolved::Parameter(parameter) = resolved else {
            continue;
        };
        if given.contains(&parameter.name.as_str()) {
            let at = name_node
                .as_ref()
                .or(value.as_ref())
                .map_or_else(|| range(source, call.syntax()), |n| range(source, n));
            out.push(Diagnostic::error(
                codes::CQL_DUPLICATE_PARAMETER,
                format!(
                    "`{}` is given more than once to `{}`",
                    parameter.name, function.name
                ),
                at,
            ));
        } else {
            given.push(parameter.name.as_str());
        }
        if let Some(value) = &value {
            parameter_value(function, parameter, value, source, out);
        }
    }
    if assigned {
        given.push("as");
    }
    missing_parameters(call, function, &given, source, out);
}

/// Resolves an argument written `name=value`.
fn named_parameter<'f>(
    function: &'f Function,
    n: &SyntaxNode,
    assigned: bool,
    source: &str,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) -> Resolved<'f> {
    let name = name_text(n, source);
    if let Some(p) = function.parameter(name) {
        if assigned && p.name == "as" {
            out.push(Diagnostic::error(
                codes::CQL_ASSIGNMENT_AS,
                format!(
                    "`as` names the output of `{}` a second time: the assignment already names it",
                    function.name
                ),
                range(source, n),
            ));
        }
        Resolved::Parameter(p)
    } else {
        let mut d = Diagnostic::error(
            codes::CQL_UNKNOWN_PARAMETER,
            format!("`{}` has no parameter `{name}`", function.name),
            range(source, n),
        );
        if let Some(s) = catalog.suggest_parameter(function, name) {
            d = d.with_suggestion(s);
        }
        out.push(d);
        Resolved::Skip
    }
}

/// Resolves an argument written without a name.
fn unnamed_parameter<'f>(
    call: &ast::FunctionCall,
    function: &'f Function,
    value: Option<&SyntaxNode>,
    given: &[&str],
    unnamed_seen: &mut bool,
    source: &str,
    out: &mut Vec<Diagnostic>,
) -> Resolved<'f> {
    // `correlate(A: {...}, B: {...})`: every named subquery binds `query`.
    let named_subquery = value.is_some_and(is_named_subquery);
    let query_given = function
        .unnamed_parameter()
        .is_some_and(|p| given.contains(&p.name.as_str()));
    // `correlate(query=A: {...}, B: {...})` is `correlate(A: {...}, B: {...})`.
    if named_subquery && (*unnamed_seen || query_given) {
        return Resolved::Skip;
    }
    let at = || value.map_or_else(|| range(source, call.syntax()), |v| range(source, v));
    match function.unnamed_parameter() {
        None => {
            out.push(Diagnostic::error(
                codes::CQL_UNNAMED_ARGUMENT,
                format!(
                    "`{}` takes no argument without a name: write `parameter=value`",
                    function.name
                ),
                at(),
            ));
            Resolved::Skip
        }
        // An array parameter gathers several (`readFile("a.csv",
        // "b.csv")`, `table(a, b)`, as CrowdStrike's examples
        // write them); any other takes one.
        Some(p) if *unnamed_seen && p.multi => Resolved::Skip,
        Some(_) if *unnamed_seen => {
            out.push(Diagnostic::error(
                codes::CQL_UNNAMED_ARGUMENT,
                format!(
                    "`{}` takes at most one argument without a name",
                    function.name
                ),
                at(),
            ));
            *unnamed_seen = true;
            Resolved::Skip
        }
        Some(p) => {
            *unnamed_seen = true;
            Resolved::Parameter(p)
        }
    }
}

/// Reports the required parameters the call leaves out.
fn missing_parameters(
    call: &ast::FunctionCall,
    function: &Function,
    given: &[&str],
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    let missing: Vec<&str> = function
        .parameters
        .iter()
        // A documented default fills a parameter the reference also calls required.
        .filter(|p| {
            p.required && p.default.is_none() && !p.deprecated && !given.contains(&p.name.as_str())
        })
        .map(|p| p.name.as_str())
        .collect();
    if !missing.is_empty() {
        let list = missing
            .iter()
            .map(|m| format!("`{m}`"))
            .collect::<Vec<_>>()
            .join(", ");
        out.push(Diagnostic::error(
            codes::CQL_MISSING_PARAMETER,
            format!("`{}` needs {list}", function.name),
            name_range(call, source),
        ));
    }
}

/// `Name: { ... }`, possibly followed by attributes (`include: [a, b]`).
fn is_named_subquery(value: &SyntaxNode) -> bool {
    match ast::AttributedExpr::cast(value.clone()) {
        Some(ast::AttributedExpr::Expr(ast::Expr::NamedSubquery(_))) => true,
        Some(ast::AttributedExpr::AttributedExpression(e)) => {
            matches!(e.expression(), Some(ast::Expr::NamedSubquery(_)))
        }
        _ => false,
    }
}

/// A literal value: a bare word or number, or a quoted string. Anything else
/// (a field reference in an expression, a call, a `?param`) is not checked.
fn literal<'s>(node: &SyntaxNode, source: &'s str) -> Option<&'s str> {
    match ast::Expr::cast(node.clone())? {
        ast::Expr::UnquotedPattern(_)
        | ast::Expr::FieldName(_)
        | ast::Expr::Number(_)
        | ast::Expr::Boolean(_)
        | ast::Expr::Tag(_) => Some(text(node, source)),
        ast::Expr::String(_) => Some(unquote(text(node, source))),
        _ => None,
    }
}

fn parameter_value(
    function: &Function,
    parameter: &Parameter,
    value: &SyntaxNode,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    if parameter.values.is_empty()
        && parameter.min.is_none()
        && parameter.max.is_none()
        && parameter.ty != "boolean"
    {
        return;
    }
    let mut values: Vec<SyntaxNode> = Vec::new();
    if let Some(array) = ast::Array::cast(value.clone()) {
        if !parameter.multi {
            return;
        }
        values.extend(array.array_elements().map(|e| e.syntax().clone()));
    } else {
        values.push(value.clone());
    }
    for node in values {
        let Some(lit) = literal(&node, source) else {
            continue;
        };
        if let Some(problem) = value_problem(parameter, lit) {
            out.push(Diagnostic::error(
                codes::CQL_PARAMETER_VALUE,
                format!("`{}` of `{}` {problem}", parameter.name, function.name),
                range(source, &node),
            ));
        }
    }
}

/// Why `lit` is not a value `parameter` takes, or `None` when it is.
#[expect(
    clippy::cast_precision_loss,
    reason = "the catalog's bounds are small integers, exact in an f64"
)]
fn value_problem(parameter: &Parameter, lit: &str) -> Option<String> {
    // Booleans are `true` or `false`. The data-types page says "strictly in
    // lowercase", but CrowdStrike's own function examples write
    // `count(..., distinct=True)`, so case is not judged.
    if parameter.ty == "boolean" {
        let ok = lit.eq_ignore_ascii_case("true") || lit.eq_ignore_ascii_case("false");
        return (!ok).then(|| format!("is `true` or `false`, not `{lit}`"));
    }
    let number = lit.parse::<f64>().ok();
    let integer_param = matches!(parameter.ty.as_str(), "integer" | "number");
    if let Some(n) = number.filter(|_| integer_param || parameter.values_open) {
        if let Some(min) = parameter.min.filter(|&m| n < m as f64) {
            return Some(format!("is at least {min}, not {lit}"));
        }
        if let Some(max) = parameter.max.filter(|&m| n > m as f64) {
            return Some(format!("is at most {max}, not {lit}"));
        }
        // A number reaches here only when the parameter is an integer or has an
        // open set, so the numbers it takes are the bounds above: nothing more
        // to judge.
        return None;
    }
    // Only an enumerated parameter has a closed set: a string parameter's
    // `values` are keywords beside free text (`parseTimestamp(format=...)`).
    let closed = parameter.ty.contains("enum") || integer_param || parameter.values_open;
    if parameter.values.is_empty() || !closed {
        return None;
    }
    // A wildcard or an empty value is not a choice the engine can judge.
    if lit.is_empty() || lit.contains('*') {
        return None;
    }
    // Exact, ignoring case. Spellings CrowdStrike's own content uses beyond the
    // reference (`order=des`) are listed in the catalog's `deprecated_values`.
    let known = parameter
        .values
        .iter()
        .chain(&parameter.deprecated_values)
        .any(|v| v.eq_ignore_ascii_case(lit));
    if known {
        return None;
    }
    let choices = parameter
        .values
        .iter()
        .map(|v| format!("`{v}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let numbers = if parameter.values_open {
        " or a number"
    } else {
        ""
    };
    Some(format!("is one of {choices}{numbers}, not `{lit}`"))
}

fn regex(node: &ast::Regex, source: &str, out: &mut Vec<Diagnostic>) {
    let Some(flags) = node.flags() else {
        return;
    };
    let flags = flags.syntax();
    let bad: String = text(flags, source)
        .chars()
        .filter(|c| !REGEX_FLAGS.contains(*c))
        .collect();
    if !bad.is_empty() {
        out.push(Diagnostic::error(
            codes::CQL_REGEX_FLAG,
            format!("unknown regex flag `{bad}`: CQL takes d, g, i, m and F"),
            range(source, flags),
        ));
    }
}

/// A string bound to a regex parameter (`regex("\d+")`) goes to the regex
/// engine, where `\d` is meant; only other strings get the escape warning.
fn regex_argument(ancestors: &[SyntaxNode], source: &str) -> bool {
    // string <- argument <- argument_list <- function_call
    let [.., call, _list, _arg] = ancestors else {
        return false;
    };
    let Some(call) = ast::FunctionCall::cast(call.clone()) else {
        return false;
    };
    // A function of the regular-expression category reads every string it is
    // given as a pattern (`replace`'s `with`, `regex`'s `field`); so does an
    // unknown one, which may be. Every parameter typed `regex` belongs to such a
    // function (`every_regex_parameter_is_in_the_regular_expression_category`).
    Catalog::cached()
        .function(call_name(&call, source))
        .is_none_or(|function| function.category.iter().any(|c| c == "regular-expression"))
}

fn string(node: &SyntaxNode, ancestors: &[SyntaxNode], source: &str, out: &mut Vec<Diagnostic>) {
    // A quoted name (`"user name" = x`, `"name"=value` in a call) is not a value.
    let raw = text(node, source);
    if !raw.contains('\\') || regex_argument(ancestors, source) {
        return;
    }
    let base = usize::from(node.text_range().start());
    // `bad_escapes` (proved): each span is the `\` and the whole character
    // after it, on char boundaries of the text.
    for (i, end) in bad_escapes(raw) {
        let next = raw.get(i + 1..end).unwrap_or_default();
        let span = opentide_core::ByteSpan::new(base + i, base + end);
        out.push(Diagnostic::warning(
            codes::CQL_STRING_ESCAPE,
            format!(
                "`\\{next}` is not a string escape CrowdStrike documents (`\\\"`, `\\\\`, `\\n`, `\\t`, `\\u`, `\\x`); write `\\\\` for a literal backslash"
            ),
            opentide_core::span_to_range(source, span),
        ));
    }
}

/// Whether a step aggregates: an aggregate function, possibly negated or
/// assigned, or a `[...]` stats shorthand.
fn aggregates(step: &ast::Step, source: &str, catalog: &Catalog) -> bool {
    let call = match step {
        ast::Step::StatsShorthand(_) => return true,
        ast::Step::FunctionCall(call) => Some(call.clone()),
        ast::Step::NegatedFunctionCall(negated) => negated.function(),
        ast::Step::Assignment(assignment) => match assignment.value() {
            Some(ast::Expr::FunctionCall(call)) => Some(call),
            _ => None,
        },
        ast::Step::FieldShorthand(shorthand) => match shorthand.function() {
            Some(ast::CallStep::FunctionCall(call)) => Some(call),
            Some(ast::CallStep::NegatedFunctionCall(negated)) => negated.function(),
            None => None,
        },
        _ => None,
    };
    call.and_then(|c| catalog.function(call_name(&c, source)))
        .is_some_and(|f| f.aggregate)
}

/// Free text after the first aggregate of a pipeline (refused since 1.190).
///
/// One pass over the tree, linear in its size: each pipeline walks only its
/// own steps, stopping at nested pipelines, which it queues. A `case` branch
/// or a `match` body runs on the events its step receives, so it starts
/// aggregated when its step comes after an aggregate; a `{ ... }` subquery
/// (`join`, `defineTable`, `correlate`) reads events of its own, so it does not.
/// An aggregate inside a branch is not carried out of it: a miss, never a
/// false finding.
fn free_text_after_aggregate(
    root: &SyntaxNode,
    source: &str,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) {
    let mut queue: Vec<(ast::Pipeline, bool)> = Vec::new();
    if let Some(pipeline) = ast::SourceFile::cast(root.clone()).and_then(|f| f.pipeline()) {
        queue.push((pipeline, false));
    }
    while let Some((pipeline, inherited)) = queue.pop() {
        let mut aggregated = inherited;
        let mut after_source = false;
        for step in pipeline.steps() {
            let mut walk = step.syntax().preorder();
            while let Some(event) = walk.next() {
                let WalkEvent::Enter(n) = event else {
                    continue;
                };
                if n.kind() == K::ERROR {
                    walk.skip_subtree();
                } else if let Some(nested) = ast::Pipeline::cast(n.clone()) {
                    let body = n
                        .parent()
                        .is_some_and(|p| matches!(p.kind(), K::CASE_BRANCH | K::MATCH_BRANCH));
                    queue.push((nested, aggregated && body));
                    walk.skip_subtree();
                } else if aggregated && let Some(free_text) = ast::FreeText::cast(n.clone()) {
                    // A bare regex is free text too ("Regex literals that are not
                    // particular to a field ... are also free-text-searches"); `*`
                    // (a `case` branch that takes every event) is no search.
                    let everything = free_text
                        .value()
                        .is_some_and(|v| text(v.syntax(), source) == "*");
                    if !everything {
                        out.push(Diagnostic::error(
                            codes::CQL_FREE_TEXT_AFTER_AGGREGATE,
                            "free-text search cannot follow an aggregate function: filter on a field, or move it before the aggregate",
                            range(source, &n),
                        ));
                    }
                }
            }
            if let Some(call) = step_call(&step) {
                let name = call_name(&call, source);
                order_checks(&call, name, aggregated, after_source, source, out);
                if catalog
                    .function(name)
                    .is_some_and(|f| f.kind.iter().any(|k| k == "source"))
                {
                    after_source = true;
                }
            }
            if aggregates(&step, source, catalog) {
                aggregated = true;
            }
        }
    }
}

/// The call a step makes, negated or not.
fn step_call(step: &ast::Step) -> Option<ast::FunctionCall> {
    match step {
        ast::Step::FunctionCall(call) => Some(call.clone()),
        ast::Step::NegatedFunctionCall(negated) => negated.function(),
        _ => None,
    }
}

/// What a call may not do after an aggregate or a source function, as the
/// 1.188/1.190 release notes and the correlate() page say.
fn order_checks(
    call: &ast::FunctionCall,
    name: &str,
    aggregated: bool,
    after_source: bool,
    source: &str,
    out: &mut Vec<Diagnostic>,
) {
    let lower = name.to_ascii_lowercase();
    if aggregated && lower == "wildcard" && !call_has_parameter(call, "field", source) {
        out.push(Diagnostic::error(
            codes::CQL_FREE_TEXT_AFTER_AGGREGATE,
            "wildcard() without `field` searches the raw event, which cannot follow an aggregate function",
            name_range(call, source),
        ));
    }
    if aggregated
        && matches!(
            lower.as_str(),
            "eventsize" | "eventinternals" | "eventfieldcount"
        )
    {
        out.push(Diagnostic::error(
            codes::CQL_EVENT_FUNCTION_AFTER_AGGREGATE,
            format!(
                "{name}() reads the raw event, which is gone after the first aggregate function"
            ),
            name_range(call, source),
        ));
    }
    if lower == "correlate" && (aggregated || after_source) {
        let what = if aggregated {
            "an aggregate function"
        } else {
            "a source function (readFile(), createEvents())"
        };
        out.push(Diagnostic::error(
            codes::CQL_CORRELATE_PLACEMENT,
            format!("correlate() cannot follow {what}"),
            name_range(call, source),
        ));
    }
}

/// Whether `call` names `parameter` among its arguments.
fn call_has_parameter(call: &ast::FunctionCall, parameter: &str, source: &str) -> bool {
    call_arguments(call)
        .into_iter()
        .any(|(n, _)| n.is_some_and(|n| name_text(&n, source).eq_ignore_ascii_case(parameter)))
}

/// A regex with named groups under `or` extracts nothing: the grammar subset
/// says an OR operand "cannot be a Regex with named groups", and the field
/// page shows `type=FOO or /disk_free=(?<space>[0-9]+)/` as one that does not
/// work.
///
/// The tree holds a run of `or` as one node; the warnings come in the order of
/// the left-nested binary tree that tree-sitter built (`((a or b) or c) or d`,
/// each node visited before its left side): the last operand first, down to the
/// third, then the first and the second.
// unproved(pending #5283)
fn regex_group_under_or(node: &ast::OrFilter, source: &str, out: &mut Vec<Diagnostic>) {
    let operands: Vec<ast::Filter> = node.filters().collect();
    let order = operands.iter().skip(2).rev().chain(operands.iter().take(2));
    for side in order {
        let ast::Filter::FreeText(side) = side else {
            continue;
        };
        let Some(ast::FreeTextValue::Regex(regex)) = side.value() else {
            continue;
        };
        let pattern = regex.pattern().map_or("", |p| text(p.syntax(), source));
        if has_named_group(pattern) {
            out.push(Diagnostic::warning(
                codes::CQL_REGEX_GROUP_UNDER_OR,
                "a regex under `or` extracts no fields: its named groups are ignored; run it as its own step",
                range(source, regex.syntax()),
            ));
        }
    }
}

/// Whether `pattern` opens a named group, `(?<name>` or `(?P<name>`: a
/// look-behind (`(?<=`, `(?<!`) names nothing, and an escaped `\(` opens nothing.
// unproved(pending #5283)
fn has_named_group(pattern: &str) -> bool {
    let mut rest = pattern;
    while let Some(at) = rest.find(['\\', '(']) {
        let from = rest.get(at..).unwrap_or_default();
        let name = from
            .strip_prefix("(?<")
            .or_else(|| from.strip_prefix("(?P<"));
        if name.is_some_and(|name| !name.starts_with(['=', '!'])) {
            return true;
        }
        // A backslash takes the character after it with it.
        let mut read = from.chars();
        if read.next() == Some('\\') {
            read.next();
        }
        rest = read.as_str();
    }
    false
}

/// `a <=> B.b` links two correlate() queries; anywhere else it is an error.
fn link_constraint(node: &SyntaxNode, above: Above, source: &str, out: &mut Vec<Diagnostic>) {
    if above.correlate.is_some() {
        return;
    }
    out.push(Diagnostic::error(
        codes::CQL_LINK_OUTSIDE_CORRELATE,
        "`<=>` links the queries of correlate(); it is not a filter",
        range(source, node),
    ));
}

/// `#event_simpleName=Name` where no Falcon event has that name.
fn event_name(node: &ast::FieldFilter, source: &str, catalog: &Catalog, out: &mut Vec<Diagnostic>) {
    let (Some(field), Some(value)) = (node.field(), node.value()) else {
        return;
    };
    let field = unquote(text(field.syntax(), source));
    if field != "#event_simpleName" && field != "event_simpleName" {
        return;
    }
    let operator = node.operator().map_or(K::ERROR, |t| t.kind());
    if !matches!(operator, K::EQ | K::NOT_EQ) {
        return;
    }
    if !matches!(
        value,
        ast::FilterOperand::UnquotedPattern(_)
            | ast::FilterOperand::String(_)
            | ast::FilterOperand::FieldName(_)
    ) {
        return;
    }
    let value = value.syntax();
    let name = unquote(text(value, source));
    if name.is_empty() || name.contains('*') || catalog.event(name).is_some() {
        return;
    }
    let mut d = Diagnostic::warning(
        codes::CQL_UNKNOWN_EVENT,
        format!(
            "`{name}` is not a Falcon event the engine knows (names are case-sensitive; a newer sensor may send events the catalog lacks)"
        ),
        range(source, value),
    );
    if let Some(s) = catalog.suggest_event(name) {
        d = d.with_suggestion(s);
    }
    out.push(d);
}

fn is_correlate(call: &ast::FunctionCall, source: &str) -> bool {
    call_name(call, source).eq_ignore_ascii_case("correlate")
}

/// Next-Gen SIEM: `correlate()` takes no other aggregate in the same query.
/// Gathered by the analysis's walk, node by node, and reported after it.
#[derive(Default)]
struct Correlation {
    has_correlate: bool,
    outside: Vec<(ast::FunctionCall, String)>,
}

impl Correlation {
    fn see(&mut self, n: &SyntaxNode, above: Above, source: &str, catalog: &Catalog) {
        let Some(n) = ast::FunctionCall::cast(n.clone()) else {
            return;
        };
        if is_correlate(&n, source) {
            self.has_correlate = true;
            return;
        }
        // Aggregates inside correlate()'s own arguments follow its rules, and
        // one inside another aggregate (`groupBy(x, function=count())`) is
        // that aggregate's finding.
        if above.correlate_or_aggregate {
            return;
        }
        if let Some(function) = catalog
            .function(call_name(&n, source))
            .filter(|f| f.aggregate)
        {
            self.outside.push((n, function.name.clone()));
        }
    }

    fn report(self, source: &str, out: &mut Vec<Diagnostic>) {
        if !self.has_correlate {
            return;
        }
        for (n, name) in self.outside {
            out.push(Diagnostic::error(
                codes::CQL_CORRELATE_AGGREGATE,
                format!(
                    "a correlation rule cannot combine correlate() with the aggregate `{name}`"
                ),
                name_range(&n, source),
            ));
        }
    }
}

#[cfg(test)]
thread_local! {
    /// The walk events the analysis's walk read on this thread: [`visits`].
    static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one walk event, in tests (ADR 0014 §7).
#[inline]
pub(crate) fn count_visit() {
    #[cfg(test)]
    VISITS.set(VISITS.get() + 1);
}

/// How many walk events (an enter and a leave per element) the analysis's
/// walks read on this thread.
#[cfg(test)]
pub(crate) fn visits() -> usize {
    VISITS.get()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// #2926: `bad_escapes` (proved) against the scan it replaced, which
    /// read the text's characters in `\`-pairs, on every text of up to five
    /// characters of `\`, `"`, the escape letters, a letter that is none, a
    /// line break and characters of two, three and four bytes. Each span is
    /// whole characters (`str::get` takes it).
    #[test]
    fn bad_escapes_is_the_character_scan() {
        let alphabet = ['\\', '"', 'n', 'x', 'q', '\n', 'é', '✓', '😀'];
        let mut texts = vec![String::new()];
        let mut last = texts.clone();
        for _ in 0..5 {
            last = last
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(last.iter().cloned());
        }
        for text in texts {
            let mut expected = Vec::new();
            let mut chars = text.char_indices();
            while let Some((i, c)) = chars.next() {
                if c != '\\' {
                    continue;
                }
                let Some((_, next)) = chars.next() else {
                    break;
                };
                if next != '\n' && next != '\r' && !['"', '\\', 'n', 't', 'u', 'x'].contains(&next)
                {
                    expected.push((i, i + 1 + next.len_utf8()));
                }
            }
            let found = bad_escapes(&text);
            assert_eq!(found, expected, "{text:?}");
            for (i, end) in found {
                assert!(text.get(i..end).is_some(), "{text:?}");
            }
        }
    }

    /// Where "the construct was not finished" is read from the error's flag, not from how
    /// its message is worded.
    #[test]
    fn an_unfinished_construct_is_read_from_the_flag_not_the_wording() {
        let error = |message: &str, says_expected: bool| SyntaxError {
            kind: opentide_parse::ErrorKind::Syntax,
            message: message.to_owned(),
            expected: opentide_parse::TokenSet::EMPTY,
            says_expected,
            gap: rowan::TextRange::new(4.into(), 4.into()),
            within: Vec::new(),
        };
        let worded = Broken::new(&[error("expected a name", false)]);
        assert_eq!((worded.any.len(), worded.unfinished.len()), (1, 0));
        let flagged = Broken::new(&[error("a name is wanted", true)]);
        assert_eq!((flagged.any.len(), flagged.unfinished.len()), (1, 1));
    }

    /// A parse error strictly inside a node breaks it; one at its end breaks it
    /// only when it says what was expected; one at its start does neither.
    #[test]
    fn a_parse_error_breaks_the_nodes_it_is_inside() {
        let (root, _) = crate::parser::parse("abc def ghi");
        let node = root.clone();
        let error = |at: u32, says_expected: bool| SyntaxError {
            kind: opentide_parse::ErrorKind::Syntax,
            message: String::new(),
            expected: opentide_parse::TokenSet::EMPTY,
            says_expected,
            gap: rowan::TextRange::new(at.into(), at.into()),
            within: Vec::new(),
        };
        let end = u32::from(node.text_range().end());
        assert!(Broken::new(&[error(4, false)]).contains(&node));
        assert!(!Broken::new(&[error(0, false)]).contains(&node));
        assert!(!Broken::new(&[error(end, false)]).contains(&node));
        assert!(Broken::new(&[error(end, true)]).contains(&node));
        assert!(!Broken::new(&[]).contains(&node));
    }

    fn param(
        ty: &str,
        values: &[&str],
        open: bool,
        min: Option<i64>,
        max: Option<i64>,
    ) -> Parameter {
        Parameter {
            name: "p".into(),
            ty: ty.into(),
            required: false,
            unnamed: false,
            multi: false,
            query: false,
            default: None,
            values: values.iter().map(|v| v.to_string()).collect(),
            values_open: open,
            deprecated_values: Vec::new(),
            min,
            max,
            aliases: Vec::new(),
            deprecated: false,
            deprecated_since: None,
        }
    }

    #[test]
    fn value_problems() {
        let order = param("enum", &["asc", "desc"], false, None, None);
        assert_eq!(value_problem(&order, "desc"), None);
        assert_eq!(value_problem(&order, "DESC"), None);
        // No loose matching: a spelling beyond the reference must be recorded
        // (the catalog lists `des` for sort/table order, as CrowdStrike's
        // dashboards write it).
        assert!(value_problem(&order, "des").is_some());
        let mut recorded = param("enum", &["asc", "desc"], false, None, None);
        recorded.deprecated_values = vec!["des".into()];
        assert_eq!(value_problem(&recorded, "des"), None);
        assert!(value_problem(&recorded, "descending_by_time").is_some());
        let boolean = param("boolean", &[], false, None, None);
        assert_eq!(value_problem(&boolean, "true"), None);
        assert_eq!(value_problem(&boolean, "True"), None);
        assert!(value_problem(&boolean, "maybe").is_some());
        // A string parameter's values are keywords beside free text.
        let format = param("string", &["seconds", "millis"], false, None, None);
        assert_eq!(value_problem(&format, "yyyy-MM-dd"), None);
        assert!(
            value_problem(&order, "down")
                .unwrap()
                .contains("`asc`, `desc`")
        );
        let limit = param("integer", &["max"], true, None, Some(200_000));
        assert_eq!(value_problem(&limit, "max"), None);
        assert_eq!(value_problem(&limit, "500"), None);
        assert!(
            value_problem(&limit, "300000")
                .unwrap()
                .contains("at most 200000")
        );
        assert!(
            value_problem(&limit, "all")
                .unwrap()
                .contains("or a number")
        );
        let bounded = param("integer", &[], false, Some(1), Some(1500));
        assert!(value_problem(&bounded, "0").is_some());
        assert_eq!(value_problem(&bounded, "12"), None);
    }

    #[test]
    fn value_problem_bounds_and_closed_sets() {
        // A bound is allowed, one past it is not.
        let bounded = param("integer", &[], false, Some(1), Some(1500));
        assert_eq!(value_problem(&bounded, "1"), None);
        assert_eq!(value_problem(&bounded, "1500"), None);
        assert_eq!(
            value_problem(&bounded, "0").as_deref(),
            Some("is at least 1, not 0")
        );
        assert_eq!(
            value_problem(&bounded, "1501").as_deref(),
            Some("is at most 1500, not 1501")
        );
        // A number is a value of an integer parameter that also has keywords...
        let counted = param("integer", &["max"], false, None, None);
        assert_eq!(value_problem(&counted, "5"), None);
        assert!(value_problem(&counted, "all").is_some());
        // ...and of an open one of any type.
        let open = param("string", &["max"], true, None, None);
        assert_eq!(value_problem(&open, "5"), None);
        assert!(value_problem(&open, "all").unwrap().contains("or a number"));
        // A closed set judges an enum, an integer and an open parameter, not a string.
        let order = param("enum", &["asc", "desc"], false, None, None);
        assert!(value_problem(&order, "down").is_some());
        // A wildcard or an empty value is not judged.
        assert_eq!(value_problem(&order, ""), None);
        assert_eq!(value_problem(&order, "de*"), None);
        assert_eq!(value_problem(&order, "*"), None);
    }
}

#[cfg(test)]
mod walk_tests {
    use super::*;
    use crate::{highlight, parser};

    /// Queries like the corpus's and CrowdStrike's rules, written here: an
    /// engine crate reads no file (`check-io-free.sh`).
    const SAMPLES: &[&str] = &[
        "#event_simpleName=ProcessRollup2 FileName=/cmd\\.exe/i | groupBy([ComputerName], function=count())",
        "#repo=base_sensor event_platform=Win | regex(\"(?<user>\\w+)\", field=UserName) | table([user, ComputerName])",
        "correlate(a: { #event_simpleName=ProcessRollup2 }, b: { #event_simpleName=NetworkConnectIP4 } , sequence=false, within=5m) | count()",
        "correlate(a: { x=1 }) | groupBy(y, function=count()) | sum(z)",
        "$saved_query(arg=1) | case { a=1 | b := 2; * } | match(file=\"x.csv\", field=y) | \"free text\" | x <=> y",
        "// comment\nFileName = \"a\\qb\" | lower(FileName) | test(len(x) > 3) | concat([a, b], as=c)",
        "groupBy([a], function=[count(), max(b)]) | head(",
        "x = | y",
    ];

    fn texts() -> Vec<String> {
        let mut out: Vec<String> = SAMPLES.iter().map(|s| (*s).to_owned()).collect();
        let cut: Vec<String> = SAMPLES
            .iter()
            .flat_map(|t| {
                t.char_indices()
                    .map(|(i, _)| t.get(..i).unwrap().to_owned())
            })
            .collect();
        out.extend(cut);
        out
    }

    /// The correlation rule's own walk, as it was before the analysis's walk
    /// gathered it.
    fn correlation_rule_walk(root: &SyntaxNode, source: &str, out: &mut Vec<Diagnostic>) {
        let catalog = Catalog::cached();
        let mut has_correlate = false;
        let mut outside: Vec<(ast::FunctionCall, &str)> = Vec::new();
        walk_with_above(
            root,
            source,
            catalog,
            |n, _, above| {
                let Some(n) = ast::FunctionCall::cast(n.clone()) else {
                    return;
                };
                if is_correlate(&n, source) {
                    has_correlate = true;
                    return;
                }
                if above.correlate_or_aggregate {
                    return;
                }
                if let Some(function) = catalog
                    .function(call_name(&n, source))
                    .filter(|f| f.aggregate)
                {
                    outside.push((n, function.name.as_str()));
                }
            },
            |_| {},
        );
        if !has_correlate {
            return;
        }
        for (n, name) in outside {
            out.push(Diagnostic::error(
                codes::CQL_CORRELATE_AGGREGATE,
                format!(
                    "a correlation rule cannot combine correlate() with the aggregate `{name}`"
                ),
                name_range(&n, source),
            ));
        }
    }

    /// The one walk gives the diagnostics and the highlight's spans of the two
    /// walks, the correlation rule's included (ADR 0014 §5a).
    #[test]
    fn one_walk_gives_the_checks_and_the_highlight_of_two() {
        let spec = opentide_highlight::HighlightSpec::shared().expect("highlight spec");
        let mut correlated = 0;
        for source in texts() {
            let (root, parse) = parser::parse(&source);
            for ctx in [Profile::default(), Profile::CORRELATION_RULE] {
                let mut spans = Vec::new();
                let one = diagnostics_with(&root, &parse.errors, &source, ctx, |t| {
                    spans.extend(highlight::span(t, &source));
                });
                // The correlation rule's findings came last, from a walk of their own.
                let mut two = diagnostics(&root, &parse.errors, &source, Profile::default());
                if ctx.correlation_rule {
                    correlation_rule_walk(&root, &source, &mut two);
                }
                assert_eq!(format!("{one:?}"), format!("{two:?}"), "{source:?}");
                correlated += one
                    .iter()
                    .filter(|d| d.code == codes::CQL_CORRELATE_AGGREGATE)
                    .count();
                assert_eq!(
                    format!("{:?}", highlight::from_spans(spec, &source, &spans)),
                    format!("{:?}", highlight::tokens(spec, &root, &source)),
                    "{source:?}"
                );
            }
        }
        assert!(correlated > 10, "{correlated} correlation findings");
    }

    /// The checks, the correlation rule and the highlight share one walk over
    /// every element, a correlation rule's included (ADR 0014 §7): each walked
    /// it. A walk reads an enter and a leave per element. The count is of
    /// those whole-tree walks; `free_text_after_aggregate` walks each
    /// pipeline step on its own, before and after this change, and is not
    /// counted.
    #[test]
    fn an_analysis_visits_each_element_once() {
        for source in [SAMPLES[2], SAMPLES[6]] {
            let (root, _) = parser::parse(source);
            let elements = root.descendants_with_tokens().count();
            let before = visits();
            crate::analyze_with(source, &Profile::CORRELATION_RULE);
            assert_eq!(visits() - before, 2 * elements, "{source:?}");
        }
    }

    /// Where the grammar recovers with an `ERROR` node, the checked nodes it holds
    /// are broken by an error of their own (`Broken`), so `diagnostics` need not
    /// remember that an ancestor is an `ERROR` node: no sequence of up to four of
    /// these tokens has a checked node under an `ERROR` node that `Broken` misses.
    #[test]
    fn a_checked_node_under_an_error_node_is_broken() {
        let tokens = [
            "lower(", "x", ")", "|", "=", "\"s\"", "/r/", ",", "{", "}", ":=", "[", "case {",
            "groupBy(",
        ];
        let checked = [
            K::FUNCTION_CALL,
            K::REGEX,
            K::STRING,
            K::LINK_CONSTRAINT,
            K::FIELD_FILTER,
            K::OR_FILTER,
        ];
        let mut error_nodes = 0;
        let mut sequences = vec![Vec::<usize>::new()];
        for _ in 0..4 {
            sequences = sequences
                .iter()
                .flat_map(|s| {
                    (0..tokens.len()).map(move |t| {
                        let mut s = s.clone();
                        s.push(t);
                        s
                    })
                })
                .collect();
            for sequence in &sequences {
                let source = sequence
                    .iter()
                    .map(|&t| tokens[t])
                    .collect::<Vec<_>>()
                    .join(" ");
                let (root, parse) = parser::parse(&source);
                let broken = Broken::new(&parse.errors);
                for node in root.descendants() {
                    if node.kind() == K::ERROR {
                        error_nodes += 1;
                        for inner in node.descendants().filter(|n| checked.contains(&n.kind())) {
                            assert!(broken.contains(&inner), "{source:?}: {inner:?}");
                        }
                    }
                }
            }
        }
        assert!(error_nodes > 1000, "{error_nodes} ERROR nodes");
    }
}
