//! There is a query that is the rule of `yaral::rule_asked`.
//!
//! What is proved ([`example`]): a query with the lines of that rule can be made, as the reader
//! makes one, and is it (`rule_asked::is_rule_of_two`). So what the theorems ask of a query alone,
//! which `rule_asked::lemma_rule_asked` has of such a rule, holds of one all at once.
//!
//! Only a function that Verus alone reads: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_yaral::reading::{
    Argument, Call, Kind, Line, Matched, Part, Path, Query, Says, Sign, Step, Window, WindowKind,
};
use vstd::prelude::*;

use super::rule_asked::{is_rule_of_two, names_told};

verus! {

/// Whether a part is a field of a variable.
spec fn is_read(part: Part, var: &str) -> bool {
    part.is matches Kind::Field(path) && path.known && path.of@ == var@
}

fn field(var: &str, a: &str, b: &str, at: ByteSpan) -> (r: Part)
    ensures
        is_read(r, var),
{
    let steps = vec![Step::Name(a.to_owned()), Step::Name(b.to_owned())];
    Part { at, is: Kind::Field(Path { of: var.to_owned(), steps, known: true }) }
}

fn variable(name: &str, at: ByteSpan) -> (r: Part)
    ensures
        r.is matches Kind::Variable(x) && x@ == name@,
{
    Part { at, is: Kind::Variable(name.to_owned()) }
}

fn compared(left: Part, sign: Sign, right: Part, at: ByteSpan) -> (r: Part)
    ensures
        r.at == at,
        r.is matches Kind::Compare(a, by, b, nocase) && *a == left && by == sign && *b == right
            && !nocase,
{
    Part { at, is: Kind::Compare(Box::new(left), sign, Box::new(right), false) }
}

fn line(at: ByteSpan, part: Part) -> (r: Line)
    ensures
        r.at == at,
        r.says == Says::Part(part),
{
    Line { at, says: Says::Part(part) }
}

/// The field that a part is.
spec fn path_of(part: Part) -> Path {
    match part.is {
        Kind::Field(path) => path,
        _ => arbitrary(),
    }
}

/// The rule of two events that share `$ip`.
fn example(at: ByteSpan) -> (r: Query)
    ensures
        exists|a: Path, b: Path, login: Path, id: Path| #[trigger]
            is_rule_of_two(r, a, b, login, id, "ip"@) && names_told(a, b, "ip"@),
{
    let first = field("e1", "principal", "ip", at);
    let second = field("e2", "principal", "ip", at);
    let kind = field("e1", "metadata", "event_type", at);
    let id = field("e1", "metadata", "id", at);
    let ghost (a, b, login, of) = (path_of(first), path_of(second), path_of(kind), path_of(id));
    let text = Part { at, is: Kind::Text(vec!["USER_LOGIN".to_owned()]) };
    let events =
        vec![
        line(at, compared(first, Sign::Eq, variable("ip", at), at)),
        line(at, compared(second, Sign::Eq, variable("ip", at), at)),
        line(at, compared(kind, Sign::Eq, text, at)),
    ];
    let window = Window { at, seconds: Some(300), kind: WindowKind::Hop };
    let matched = vec![Matched { at, by: vec![variable("ip", at)], window: Some(window) }];
    let id = Argument { at, name: None, value: Some(id), value_at: Some(at) };
    let count = Call { name: "count".to_owned(), args: vec![id], nocase: false };
    let count = Part { at, is: Kind::Call(count) };
    let outcome = vec![line(at, compared(variable("n", at), Sign::Eq, count, at))];
    let three = Part { at, is: Kind::Int(3) };
    let more = compared(variable("n", at), Sign::Gt, three, at);
    let all = vec![variable("e1", at), variable("e2", at), more];
    let condition = vec![line(at, Part { at, is: Kind::And(all) })];
    let r = Query {
        at,
        events,
        matched,
        outcome,
        condition,
        options: Vec::new(),
        export: Vec::new(),
        dedup: Vec::new(),
        order: Vec::new(),
        limit: Vec::new(),
        limit_unsaid: false,
        select: Vec::new(),
        unselect: Vec::new(),
        setup: Vec::new(),
    };
    proof {
        reveal_strlit("e1");
        reveal_strlit("e2");
        assert("e1"@[1] != "e2"@[1]);
        reveal_strlit("n");
        reveal_strlit("ip");
        assert(a.of@ != b.of@);
        assert("ip"@[0] != "e1"@[0] && "ip"@[0] != "e2"@[0]);
        assert("n"@.len() == 1 && "ip"@.len() == 2);
        assert(names_told(a, b, "ip"@));
        assert(is_rule_of_two(r, a, b, login, of, "ip"@));
    }
    r
}

} // verus!
