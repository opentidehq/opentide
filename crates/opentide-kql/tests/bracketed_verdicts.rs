//! What Kusto accepts and refuses of a bracketed name, a call and a type (#4879): each verdict
//! is that of Kusto 12.4.1.

use opentide_kql::{Dialect, analyze};

fn refused(text: &str) -> bool {
    analyze(text, Dialect::Sentinel)
        .diagnostics
        .iter()
        .any(|d| d.code.as_str() == "kql_parse_error")
}

#[test]
fn what_kusto_accepts_has_no_syntax_error() {
    for text in [
        "print ['strlen']('abc')",
        "let ['my f'] = (x: int) { x + 1 }; print ['my f'](1)",
        "let ['T'] = () { U }; ['T']() | take 1",
        "T | invoke ['g']()",
        "union ['T'](), U",
        "T | extend a.['f'](1)",
        "T | extend a['f']",
        "T | mv-expand kind=array ['a b']",
        "database('d').f(1) | take 1",
        "T | evaluate f(a) : (*)",
        "T | evaluate f(a) : (*, ['b c']: string)",
        "T | evaluate f(a) : (b: string, c: long)",
        "print typeof()",
        "print typeof(*)",
        "print typeof(long)",
        "print typeof(a: string)",
        "print typeof(*, a: int)",
        "print typeof(a: int, b: string)",
        "print dynamic(null)",
        "T | make-graph a --> b with_node_id=id",
        "T | project ['f' ], [@'g'], [h'h'], [~~~i~~~]",
        "T | project d[ 'f' ], d.[ 'f' ], d.[ 'f' ](1), [ 'f' ].b",
        "T | parse a with 'x' [ 'b' ] 'y' [ 'c' ]",
        "[ 'T' ] | join [ 'U' ] on [ 'a' ]",
        "database('d').[ 'T' ] | take 1",
        "let [ 'x' ] = 1; print [ 'strlen' ]('a')",
        "datatable([ 'a' ]: string) [ 'b' ]",
        "T | where a in ([ 'x' ])",
        "print dynamic([ 'a' ])",
        "print dynamic('a' 'b')",
        "print dynamic([['a'], ['b'], ['c'], ['d'], ['e'], ['f'], ['g']])",
        "print dynamic({'a': ['b'], 'c': ['d'], 'e': ['f'], 'g': ['h'], 'i': ['j'], 'k': ['l']})",
    ] {
        assert!(!refused(text), "{text}");
    }
}

#[test]
fn what_kusto_refuses_is_a_syntax_error() {
    for text in [
        "T | evaluate f(a) : (b)",
        "print dynamic()",
        "T | project ['f', 'g']",
        "T | project d[ 'f' ](1)",
        "T | project [h ' f']",
        "T | mv-expand a to typeof([ 'b' ])",
        "T | join dynamic() on a",
        "print typeof(1)",
        "print typeof(\"a\")",
        "print typeof(a + b)",
        "print typeof(long, string)",
        "print typeof(f(1))",
        "print typeof((a: string))",
        "T | join where() on a",
        "T | join kind=['inner'] U on a",
        "T | make-graph a --> b with_node_id=1",
        "T | make-graph a --> b with_node_id=\"x\"",
    ] {
        assert!(refused(text), "{text}");
    }
}
