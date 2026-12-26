//! What a query reads: its event variables and where their rows come from, the fields of each,
//! and the variables that each placeholder is assigned from.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::starts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Line, Part, Query, Says, Sign, Step as Written};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{From, Root, Step};

verus! {

/// One read of a field or of a data table's column.
pub ghost struct Use {
    /// The variable: an event's name, `""`, or `%table`.
    pub var: Text,
    /// The source that the path names.
    pub root: Root,
    /// The names of the path behind the source.
    pub names: Seq<Text>,
    /// Whether it reads one element of a repeated field on the way, so that the event has a copy
    /// for each.
    pub unnests: bool,
}

/// The source that a path names with its first step: `udm`, which may be left out, `graph` or
/// `detection` (context-aware analytics).
pub open spec fn root_of(steps: Seq<Written>) -> Root {
    if steps.len() > 0 && (steps[0] matches Written::Name(n) && n@ == "graph"@) {
        Root::Graph
    } else if steps.len() > 0 && (steps[0] matches Written::Name(n) && n@ == "detection"@) {
        Root::Detection
    } else {
        Root::Udm
    }
}

/// The steps behind the source.
pub open spec fn behind_root(steps: Seq<Written>) -> Seq<Written> {
    if steps.len() > 0 && (steps[0] matches Written::Name(n) && (n@ == "udm"@ || n@ == "graph"@ || n@
        == "detection"@)) {
        steps.skip(1)
    } else {
        steps
    }
}

/// The names of the fields that some steps go by: a key and a place are no field.
pub open spec fn names_of(steps: Seq<Written>) -> Seq<Text>
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        let before = names_of(steps.drop_last());
        match steps.last() {
            Written::Name(n) => before.push(n@),
            _ => before,
        }
    }
}

/// Whether a path has no key and no place.
pub open spec fn is_plain(steps: Seq<Written>) -> bool {
    forall|i: int| 0 <= i < steps.len() ==> (#[trigger] steps[i]) is Name
}

/// The steps as what a group has of a field is found by.
pub open spec fn steps_of(steps: Seq<Written>) -> Seq<Step> {
    steps.map_values(
        |s: Written|
            match s {
                Written::Name(n) => Step::Name(n@),
                Written::Key(k) => Step::Key(k@),
                Written::Number(n) => Step::Place(n as int),
            },
    )
}

/// The name of a data table's row among the variables.
pub open spec fn table_var(table: Text) -> Text {
    seq!['%'] + table
}

/// Whether a variable is a data table's row.
pub open spec fn is_table(var: Text) -> bool {
    var.len() > 0 && var[0] == '%'
}

/// Whether a function reads a repeated field whole: the `arrays` functions take the list
/// (functions), and `group` takes the values of each field (functions, "group").
pub open spec fn takes_lists(function: Text) -> bool {
    starts(function, "arrays."@) || function == "group"@
}

/// What a part reads. `listed` says that it is read behind `any` or `all`, or as a list, where
/// the list is that of the event and no copy of it (repeated fields: "Expressions on repeated
/// fields which use any or all operate on the list in event_original").
pub open spec fn uses(part: Part, listed: bool) -> Seq<Use>
    decreases part,
{
    match part.is {
        Kind::Field(path) => seq![
            Use {
                var: path.of@,
                root: root_of(path.steps@),
                names: names_of(behind_root(path.steps@)),
                // "Array indexing cannot be combined with any or all", and a key below a
                // repeated field "will deterministic return the first value" (expressions):
                // neither reads a copy.
                unnests: !listed && is_plain(path.steps@),
            },
        ],
        Kind::Column(table, column) => seq![
            Use { var: table_var(table@), root: Root::Udm, names: seq![column@], unnests: false },
        ],
        Kind::And(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    uses(of@[i], listed)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Or(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    uses(of@[i], listed)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Of(_, of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    uses(of@[i], listed)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::If(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    uses(of@[i], listed)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Array(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    uses(of@[i], listed)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Broken(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    uses(of@[i], listed)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Deep(of, _) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    uses(of@[i], listed)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Not(of) => uses(*of, listed),
        Kind::Minus(of) => uses(*of, listed),
        Kind::Each(_, of) => uses(*of, true),
        Kind::Compare(a, _, b, _) => uses(*a, listed) + uses(*b, listed),
        // The column beside `in` is a list to look in, and no row of the table.
        Kind::In(a, _, _, _) => uses(*a, listed),
        Kind::Math(first, rest) => uses(*first, listed) + Seq::new(
            rest@.len(),
            |i: int|
                if 0 <= i < rest@.len() {
                    uses(rest@[i].1, listed)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Call(call) => Seq::new(
            call.args@.len(),
            |i: int|
                if 0 <= i < call.args@.len() {
                    match call.args@[i].value {
                        Some(v) => uses(v, listed || (takes_lists(call.name@) && v.is is Field)),
                        None => Seq::empty(),
                    }
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Write(write) => Seq::new(
            write.args@.len(),
            |i: int|
                if 0 <= i < write.args@.len() {
                    match write.args@[i].value {
                        Some(v) => uses(v, listed),
                        None => Seq::empty(),
                    }
                } else {
                    Seq::empty()
                },
        ).flatten(),
        _ => Seq::empty(),
    }
}

/// The variables that are no event, `$x`, that a part names.
pub open spec fn named(part: Part) -> Seq<Text>
    decreases part,
{
    match part.is {
        Kind::Variable(x) => seq![x@],
        Kind::And(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    named(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Or(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    named(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Of(_, of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    named(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::If(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    named(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Array(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    named(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Broken(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    named(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Deep(of, _) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    named(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Not(of) => named(*of),
        Kind::Minus(of) => named(*of),
        Kind::Each(_, of) => named(*of),
        Kind::Compare(a, _, b, _) => named(*a) + named(*b),
        Kind::In(a, _, _, _) => named(*a),
        Kind::Math(first, rest) => named(*first) + Seq::new(
            rest@.len(),
            |i: int|
                if 0 <= i < rest@.len() {
                    named(rest@[i].1)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Call(call) => Seq::new(
            call.args@.len(),
            |i: int|
                if 0 <= i < call.args@.len() {
                    match call.args@[i].value {
                        Some(v) => named(v),
                        None => Seq::empty(),
                    }
                } else {
                    Seq::empty()
                },
        ).flatten(),
        _ => Seq::empty(),
    }
}

/// The expressions of some lines.
pub open spec fn parts_of(lines: Seq<Line>) -> Seq<Part>
    decreases lines.len(),
{
    if lines.len() == 0 {
        Seq::empty()
    } else {
        let before = parts_of(lines.drop_last());
        match lines.last().says {
            Says::Part(p) => before.push(p),
            _ => before,
        }
    }
}

/// What `match` groups by.
pub open spec fn match_by(query: Query) -> Seq<Part> {
    if query.matched@.len() > 0 {
        query.matched@[0].by@
    } else {
        Seq::empty()
    }
}

/// The parts that read events and make copies of them: those of `events`, `match` and `outcome`.
/// "When a rule references a repeated field in an event variable with multiple elements, each
/// element splits into a separate event row" (known issues), in `outcome` too.
pub open spec fn reading_parts(query: Query) -> Seq<Part> {
    parts_of(query.events@) + match_by(query) + parts_of(query.outcome@)
}

/// Every read of the parts that make copies.
pub open spec fn all_uses(parts: Seq<Part>) -> Seq<Use> {
    parts.map_values(|p: Part| uses(p, false)).flatten()
}

/// The variables of the `cross join` lines.
pub open spec fn crossed(lines: Seq<Line>) -> Seq<Text>
    decreases lines.len(),
{
    if lines.len() == 0 {
        Seq::empty()
    } else {
        let before = crossed(lines.drop_last());
        match lines.last().says {
            Says::Cross(vars) => before + vars@.map_values(|v: String| v@),
            _ => before,
        }
    }
}

/// Some things, each once, in the order of their first.
pub open spec fn once<T>(names: Seq<T>) -> Seq<T>
    decreases names.len(),
{
    if names.len() == 0 {
        names
    } else {
        let before = once(names.drop_last());
        if before.contains(names.last()) {
            before
        } else {
            before.push(names.last())
        }
    }
}

/// The event variables of a query, and its data tables' rows, each once.
pub open spec fn variables(query: Query) -> Seq<Text> {
    let read = all_uses(reading_parts(query) + parts_of(query.condition@));
    once(read.map_values(|u: Use| u.var) + crossed(query.events@))
}

/// Whether some read of a variable names a source.
pub open spec fn reads_root(query: Query, var: Text, root: Root) -> bool {
    let read = all_uses(reading_parts(query));
    exists|i: int| 0 <= i < read.len() && (#[trigger] read[i]).var == var && read[i].root == root
}

/// Where the rows of a variable come from. A named stage before this one is read by its name.
pub open spec fn from_of(query: Query, stages: Set<Text>, var: Text) -> From {
    if is_table(var) {
        From::Table(var.skip(1))
    } else if stages.contains(var) {
        From::Stage(var)
    } else if reads_root(query, var, Root::Graph) {
        From::Graph
    } else if reads_root(query, var, Root::Detection) {
        From::Detections
    } else {
        From::Events
    }
}

/// The two ways in which an `=` may assign a placeholder: its name, and what it is assigned.
/// "`<EVENT_FIELD> = <VAR>` … Both are equivalent" (events syntax).
pub open spec fn sides(part: Part) -> Seq<(Text, Part)> {
    match part.is {
        Kind::Compare(a, Sign::Eq, b, _) => {
            let left = match a.is {
                Kind::Variable(x) => seq![(x@, *b)],
                _ => Seq::empty(),
            };
            let right = match b.is {
                Kind::Variable(x) => seq![(x@, *a)],
                _ => Seq::empty(),
            };
            left + right
        },
        _ => Seq::empty(),
    }
}

/// The event variables that a placeholder is assigned from, directly or through other
/// placeholders, within `fuel` steps.
pub open spec fn sharers(query: Query, x: Text, fuel: nat) -> Set<Text>
    decreases fuel, 0nat, 0nat,
{
    if fuel == 0 {
        Set::empty()
    } else {
        sharers_in(query, x, (fuel - 1) as nat, parts_of(query.events@))
    }
}

/// The same, of the assignments among some parts.
pub open spec fn sharers_in(query: Query, x: Text, fuel: nat, parts: Seq<Part>) -> Set<Text>
    decreases fuel, 2nat, parts.len(),
{
    if parts.len() == 0 {
        Set::empty()
    } else {
        sharers_in(query, x, fuel, parts.drop_last()) + sharers_of_sides(
            query,
            x,
            fuel,
            sides(parts.last()),
        )
    }
}

/// The same, of the two ways of one part.
pub open spec fn sharers_of_sides(
    query: Query,
    x: Text,
    fuel: nat,
    ways: Seq<(Text, Part)>,
) -> Set<Text>
    decreases fuel, 1nat, ways.len(),
{
    if ways.len() == 0 {
        Set::empty()
    } else {
        let before = sharers_of_sides(query, x, fuel, ways.drop_last());
        let (name, other) = ways.last();
        if name == x {
            let fields = uses(other, false).filter(|u: Use| !is_table(u.var));
            before + fields.map_values(|u: Use| u.var).to_set() + sharers_named(
                query,
                named(other),
                fuel,
            )
        } else {
            before
        }
    }
}

/// The sharers of each of some placeholders.
pub open spec fn sharers_named(query: Query, names: Seq<Text>, fuel: nat) -> Set<Text>
    decreases fuel, 0nat, names.len() + 1,
{
    if names.len() == 0 || fuel == 0 {
        Set::empty()
    } else {
        sharers_named(query, names.drop_last(), fuel) + sharers(query, names.last(), fuel)
    }
}

/// The event variables that a placeholder is assigned from.
pub open spec fn assigned_from(query: Query, x: Text) -> Set<Text> {
    sharers(query, x, query.events@.len() + 1)
}

} // verus!
