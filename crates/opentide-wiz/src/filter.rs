//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md, Verification V4.
//!
//! The typed check of a filter tree against the catalogue. The tree is an arena: node 0
//! is the root, and a child's index is greater than its parent's. A node that breaks that
//! order is reported, never followed, so the check ends on any input.
//!
//! [`check`] returns exactly the findings `problems` defines, and they hold no error
//! exactly when `valid` holds: every key is a field of its group or kind, every value has
//! its shape, every value of a closed enum is listed, and no group, leaf or list is empty.

use vstd::prelude::*;

/// What one value of a field may be.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    /// A boolean.
    Bool,
    /// A string.
    Str,
    /// A number.
    Number,
    /// A whole number of 64 bits (Go's `int`).
    Int,
    /// An RFC 3339 time.
    DateTime,
    /// A string, number or boolean.
    Scalar,
    /// A value of the enum with this index.
    Enum(usize),
    /// An object of the group with this index.
    Object(usize),
}

/// The shape of a field's value.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    /// One item.
    One(Item),
    /// A non-empty list of items.
    List(Item),
    /// The top level's `and` and `or`: a non-empty list of groups of this index.
    Groups(usize),
}

/// A field of a group or an operator of a kind.
#[verus_verify]
#[derive(Debug)]
pub struct Field {
    /// The name, as Wiz writes it.
    pub name: Vec<u8>,
    /// The shape of its value.
    pub shape: Shape,
}

/// A filter group or a filter kind.
#[verus_verify]
#[derive(Debug)]
pub struct Group {
    /// Whether the fields are a kind's operators: it decides the code of an unknown name.
    pub operators: bool,
    /// The fields.
    pub fields: Vec<Field>,
    /// The group's dotted path, or the kind's name.
    pub name: Vec<u8>,
}

/// The catalogue: groups and kinds (the top level first) and enums (`None`: open).
#[verus_verify]
#[derive(Debug)]
pub struct Catalogue {
    /// Groups and kinds.
    pub groups: Vec<Group>,
    /// The enums' values.
    pub enums: Vec<Option<Vec<Vec<u8>>>>,
    /// The raw records whose top-level fields are published (`raw-records.json`).
    pub records: Vec<Record>,
}

/// The top-level fields of one raw record, and the origins whose record it is.
#[verus_verify]
#[derive(Debug)]
pub struct Record {
    /// The origins.
    pub origins: Vec<Vec<u8>>,
    /// The fields.
    pub fields: Vec<Vec<u8>>,
}

/// One node of a filter tree.
#[verus_verify]
#[derive(Debug)]
pub enum Value {
    /// An object: each member's name and the index of its value.
    Object(Vec<(Vec<u8>, usize)>),
    /// A list: the indexes of its items.
    List(Vec<usize>),
    /// A boolean.
    Bool(bool),
    /// A string.
    String(Vec<u8>),
    /// A whole number in the range of an `i64`, written with no fraction or exponent.
    Int(i64),
    /// Any other finite number, as its IEEE 754 bits.
    Float(u64),
    /// `null`, or anything no shape takes.
    Null,
}

/// The code of a finding.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// `wiz_filter`: an empty group, leaf, `and` or `or`.
    Filter,
    /// `wiz_filter_key`: a key that is neither a filter key nor a group there.
    FilterKey,
    /// `wiz_filter_operator`: an operator the key's kind does not take.
    FilterOperator,
    /// `wiz_filter_value`: a value of the wrong shape or outside a closed enum.
    FilterValue,
    /// `wiz_filter_value_open`: a value of an open enum (a warning).
    ValueOpen,
    /// `wiz_filter_path`: a raw record path no dialect takes (V7, not found by [`check`]).
    Path,
    /// `wiz_filter_path_unusual`: a path Wiz may not take (a warning).
    PathUnusual,
    /// `wiz_filter_regex`: a pattern no dialect takes (V8, not found by [`check`]).
    Regex,
    /// `wiz_filter_regex_unusual`: a pattern Wiz may not take (a warning).
    RegexUnusual,
    /// `wiz_filter_path_origin`: a path whose source the filter does not name, or does
    /// not have (a warning).
    PathOrigin,
    /// `wiz_filter_never_matches`: a filter that no event matches (a warning).
    NeverMatches,
}

impl Code {
    /// The code as the spec names it.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Code::Filter => "wiz_filter",
            Code::FilterKey => "wiz_filter_key",
            Code::FilterOperator => "wiz_filter_operator",
            Code::FilterValue => "wiz_filter_value",
            Code::ValueOpen => "wiz_filter_value_open",
            Code::Path => "wiz_filter_path",
            Code::PathUnusual => "wiz_filter_path_unusual",
            Code::Regex => "wiz_filter_regex",
            Code::RegexUnusual => "wiz_filter_regex_unusual",
            Code::PathOrigin => "wiz_filter_path_origin",
            Code::NeverMatches => "wiz_filter_never_matches",
        }
    }

    /// Whether the finding is a warning, not an error.
    #[must_use]
    pub fn is_warning(self) -> bool {
        matches!(
            self,
            Code::ValueOpen
                | Code::PathUnusual
                | Code::RegexUnusual
                | Code::PathOrigin
                | Code::NeverMatches
        )
    }
}

/// A finding at a node of the tree.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Finding {
    /// What is wrong.
    pub code: Code,
    /// The node it is wrong at: for an unknown name, the node of its value.
    pub node: usize,
}

/// One finding.
#[verus_spec(r => ensures r@ == seq![Finding { code, node }])]
fn one(code: Code, node: usize) -> Vec<Finding> {
    let v = vec![Finding { code, node }];
    proof! { assert(v@ =~= seq![Finding { code, node }]); }
    v
}

/// No finding.
#[verus_spec(r => ensures r@ == Seq::<Finding>::empty())]
fn none() -> Vec<Finding> {
    Vec::new()
}

/// Byte equality.
#[verus_spec(r => ensures r == (a@ == b@))]
pub(crate) fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof! { assert(a@ =~= b@); }
    true
}

/// The shape of the first field named `name`.
#[verus_spec(r => ensures r == field(fields@, name@))]
pub(crate) fn find(fields: &[Field], name: &[u8]) -> Option<Shape> {
    let mut j = 0;
    proof! { assert(fields@.skip(0) =~= fields@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= fields@.len(),
            field(fields@, name@) == field(fields@.skip(j as int), name@),
        decreases fields@.len() - j,
    ))]
    while j < fields.len() {
        proof_decl! { let ghost rest = fields@.skip(j as int); }
        proof! {
            assert(rest[0] == fields@[j as int]);
            assert(rest.skip(1) =~= fields@.skip(j + 1));
        }
        if bytes_eq(fields[j].name.as_slice(), name) {
            return Some(fields[j].shape);
        }
        j += 1;
    }
    None
}

/// Whether `value` is one of `values`.
#[verus_spec(r => ensures r == listed(values@, value@))]
pub(crate) fn contains(values: &[Vec<u8>], value: &[u8]) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= values@.len(),
            forall|k: int| 0 <= k < j ==> (#[trigger] values@[k])@ != value@,
        decreases values@.len() - j,
    ))]
    while j < values.len() {
        if bytes_eq(values[j].as_slice(), value) {
            return true;
        }
        j += 1;
    }
    false
}

/// The findings of a string where a value of the enum `e` is expected.
#[verus_spec(r => ensures r@ == enum_problems(*c, e as int, value@, i))]
fn check_enum(c: &Catalogue, e: usize, value: &[u8], i: usize) -> Vec<Finding> {
    if e >= c.enums.len() {
        return one(Code::FilterValue, i);
    }
    match &c.enums[e] {
        None => one(Code::ValueOpen, i),
        Some(values) => {
            if contains(values.as_slice(), value) {
                none()
            } else {
                one(Code::FilterValue, i)
            }
        }
    }
}

/// The findings of node `i` as one `item`.
#[verus_spec(r =>
    ensures r@ == item_problems(tree@, *c, i as int, item),
    decreases tree@.len() - i, 2int,
)]
fn check_item(tree: &[Value], c: &Catalogue, i: usize, item: Item) -> Vec<Finding> {
    if i >= tree.len() {
        return one(Code::FilterValue, i);
    }
    let ok = match item {
        Item::Object(g) => return check_object(tree, c, i, g),
        Item::Enum(e) => {
            return match &tree[i] {
                Value::String(s) => check_enum(c, e, s.as_slice(), i),
                _ => one(Code::FilterValue, i),
            };
        }
        Item::Bool => matches!(&tree[i], Value::Bool(_)),
        Item::Str => matches!(&tree[i], Value::String(_)),
        Item::Number => matches!(&tree[i], Value::Int(_) | Value::Float(_)),
        Item::Int => matches!(&tree[i], Value::Int(_)),
        Item::DateTime => match &tree[i] {
            Value::String(s) => crate::time::is_rfc3339(s.as_slice()),
            _ => false,
        },
        Item::Scalar => matches!(
            &tree[i],
            Value::String(_) | Value::Int(_) | Value::Float(_) | Value::Bool(_)
        ),
    };
    if ok {
        none()
    } else {
        one(Code::FilterValue, i)
    }
}

/// The findings of node `i` as an object of the group `g`.
#[verus_spec(r =>
    ensures r@ == object_problems(tree@, *c, i as int, g as int),
    decreases tree@.len() - i, 1int,
)]
fn check_object(tree: &[Value], c: &Catalogue, i: usize, g: usize) -> Vec<Finding> {
    if i >= tree.len() || g >= c.groups.len() {
        return one(Code::Filter, i);
    }
    let Value::Object(members) = &tree[i] else {
        return one(Code::Filter, i);
    };
    if members.is_empty() {
        return one(Code::Filter, i);
    }
    let group = &c.groups[g];
    let mut out = none();
    let mut k = members.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < tree@.len(),
            g < c.groups@.len(),
            *group == c.groups@[g as int],
            tree@[i as int] == Value::Object(*members),
            k <= members@.len(),
            out@ == member_problems(tree@, *c, i as int, g as int, k as int),
        decreases k,
    ))]
    while k > 0 {
        k -= 1;
        let child = members[k].1;
        let mut head = match find(group.fields.as_slice(), members[k].0.as_slice()) {
            None => {
                if group.operators {
                    one(Code::FilterOperator, child)
                } else {
                    one(Code::FilterKey, child)
                }
            }
            Some(shape) => {
                if i < child && child < tree.len() {
                    check_shape(tree, c, child, shape)
                } else {
                    one(Code::FilterValue, child)
                }
            }
        };
        head.append(&mut out);
        out = head;
    }
    out
}

/// The findings of node `i` as a value of `shape`.
#[verus_spec(r =>
    ensures r@ == problems(tree@, *c, i as int, shape),
    decreases tree@.len() - i, 4int,
)]
fn check_shape(tree: &[Value], c: &Catalogue, i: usize, shape: Shape) -> Vec<Finding> {
    let (item, code) = match shape {
        Shape::One(item) => return check_item(tree, c, i, item),
        Shape::List(item) => (item, Code::FilterValue),
        Shape::Groups(g) => (Item::Object(g), Code::Filter),
    };
    if i >= tree.len() {
        return one(code, i);
    }
    let Value::List(items) = &tree[i] else {
        return one(code, i);
    };
    if items.is_empty() {
        return one(code, i);
    }
    let mut out = none();
    let mut k = items.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < tree@.len(),
            tree@[i as int] == Value::List(*items),
            k <= items@.len(),
            out@ == list_problems(tree@, *c, i as int, item, k as int),
        decreases k,
    ))]
    while k > 0 {
        k -= 1;
        let child = items[k];
        let mut head = if i < child && child < tree.len() {
            check_item(tree, c, child, item)
        } else {
            one(Code::FilterValue, child)
        };
        head.append(&mut out);
        out = head;
    }
    out
}

/// Every finding of the filter tree, in the order of the text. The filter is valid exactly
/// when none is an error.
#[must_use]
#[verus_spec(r =>
    ensures
        r@ == object_problems(tree@, *c, 0, 0),
        no_error(r@) <==> valid(tree@, *c),
)]
pub fn check(tree: &[Value], c: &Catalogue) -> Vec<Finding> {
    let out = check_object(tree, c, 0, 0);
    proof! { lemma_object(tree@, *c, 0, 0); }
    out
}

verus! {

/// The members of an object; none for anything else.
pub open spec fn members_of(v: Value) -> Seq<(Vec<u8>, usize)> {
    match v {
        Value::Object(members) => members@,
        _ => Seq::empty(),
    }
}

/// The items of a list; none for anything else.
pub open spec fn items_of(v: Value) -> Seq<usize> {
    match v {
        Value::List(items) => items@,
        _ => Seq::empty(),
    }
}

/// The first field named `name`.
pub open spec fn field(fields: Seq<Field>, name: Seq<u8>) -> Option<Shape>
    decreases fields.len(),
{
    if fields.len() == 0 {
        None
    } else if fields[0].name@ == name {
        Some(fields[0].shape)
    } else {
        field(fields.skip(1), name)
    }
}

/// Whether `value` is one of `values`.
pub open spec fn listed(values: Seq<Vec<u8>>, value: Seq<u8>) -> bool {
    exists|k: int| 0 <= k < values.len() && (#[trigger] values[k])@ == value
}

// ---- What valid means: "every key is a field of its group or kind, every value has its
// shape, every value of a closed enum is listed, and no group, leaf or list is empty" ----
/// The whole tree is a valid top-level group.
pub open spec fn valid(tree: Seq<Value>, c: Catalogue) -> bool {
    valid_object(tree, c, 0, 0)
}

/// Node `i` is a non-empty object of fields of group `g`, each with a valid value.
pub open spec fn valid_object(tree: Seq<Value>, c: Catalogue, i: int, g: int) -> bool
    decreases tree.len() - i, 1int,
{
    &&& 0 <= i < tree.len()
    &&& 0 <= g < c.groups@.len()
    &&& tree[i] matches Value::Object(members) && members@.len() > 0 && forall|k: int|
        0 <= k < members@.len() ==> valid_member(tree, c, i, g, #[trigger] members@[k])
}

/// The member's name is a field of group `g`, and its value, a later node, has its shape.
pub open spec fn valid_member(
    tree: Seq<Value>,
    c: Catalogue,
    i: int,
    g: int,
    m: (Vec<u8>, usize),
) -> bool
    decreases tree.len() - i, 0int,
{
    &&& 0 <= g < c.groups@.len()
    &&& field(c.groups@[g].fields@, m.0@) matches Some(shape) && 0 <= i < m.1 < tree.len()
        && valid_shape(tree, c, m.1 as int, shape)
}

/// Node `i` has `shape`.
pub open spec fn valid_shape(tree: Seq<Value>, c: Catalogue, i: int, shape: Shape) -> bool
    decreases tree.len() - i, 3int,
{
    match shape {
        Shape::One(item) => valid_item(tree, c, i, item),
        Shape::List(item) => valid_list(tree, c, i, item),
        Shape::Groups(g) => valid_list(tree, c, i, Item::Object(g)),
    }
}

/// Node `i` is a non-empty list of `item`s.
pub open spec fn valid_list(tree: Seq<Value>, c: Catalogue, i: int, item: Item) -> bool
    decreases tree.len() - i, 2int,
{
    &&& 0 <= i < tree.len()
    &&& tree[i] matches Value::List(items) && items@.len() > 0 && forall|k: int|
        0 <= k < items@.len() ==> i < (#[trigger] items@[k]) < tree.len() && valid_item(
            tree,
            c,
            items@[k] as int,
            item,
        )
}

/// Node `i` is one `item`.
pub open spec fn valid_item(tree: Seq<Value>, c: Catalogue, i: int, item: Item) -> bool
    decreases tree.len() - i, 2int,
{
    &&& 0 <= i < tree.len()
    &&& match item {
        Item::Bool => tree[i] is Bool,
        Item::Str => tree[i] is String,
        Item::Number => tree[i] is Int || tree[i] is Float,
        Item::Int => tree[i] is Int,
        Item::DateTime => tree[i] matches Value::String(s) && crate::time::rfc3339(s@),
        Item::Scalar => tree[i] is String || tree[i] is Int || tree[i] is Float || tree[i] is Bool,
        Item::Enum(e) => tree[i] matches Value::String(s) && e < c.enums@.len()
            && match c.enums@[e as int] {
            None => true,
            Some(values) => listed(values@, s@),
        },
        Item::Object(g) => valid_object(tree, c, i, g as int),
    }
}

// ---- What is reported ----
/// The findings of a string against the enum `e`.
pub open spec fn enum_problems(c: Catalogue, e: int, value: Seq<u8>, i: usize) -> Seq<Finding> {
    if !(0 <= e < c.enums@.len()) {
        seq![Finding { code: Code::FilterValue, node: i }]
    } else {
        match c.enums@[e] {
            None => seq![Finding { code: Code::ValueOpen, node: i }],
            Some(values) => if listed(values@, value) {
                Seq::empty()
            } else {
                seq![Finding { code: Code::FilterValue, node: i }]
            },
        }
    }
}

/// The findings of node `i` as one `item`.
pub open spec fn item_problems(tree: Seq<Value>, c: Catalogue, i: int, item: Item) -> Seq<Finding>
    decreases tree.len() - i, 2int, 0int,
{
    let bad = seq![Finding { code: Code::FilterValue, node: i as usize }];
    if !(0 <= i < tree.len()) {
        bad
    } else {
        match item {
            Item::Object(g) => object_problems(tree, c, i, g as int),
            Item::Enum(e) => match tree[i] {
                Value::String(s) => enum_problems(c, e as int, s@, i as usize),
                _ => bad,
            },
            _ => if valid_item(tree, c, i, item) {
                Seq::empty()
            } else {
                bad
            },
        }
    }
}

/// The findings of node `i` as an object of group `g`.
pub open spec fn object_problems(tree: Seq<Value>, c: Catalogue, i: int, g: int) -> Seq<Finding>
    decreases tree.len() - i, 1int, 0int,
{
    let empty = seq![Finding { code: Code::Filter, node: i as usize }];
    if !(0 <= i < tree.len() && 0 <= g < c.groups@.len()) {
        empty
    } else {
        match tree[i] {
            Value::Object(members) => if members@.len() == 0 {
                empty
            } else {
                member_problems(tree, c, i, g, 0)
            },
            _ => empty,
        }
    }
}

/// The findings of the members of the object at `i`, from the `k`th on.
pub open spec fn member_problems(tree: Seq<Value>, c: Catalogue, i: int, g: int, k: int) -> Seq<
    Finding,
>
    decreases
            tree.len() - i,
            0int,
            (match tree[i] {
                Value::Object(members) => members@.len() - k,
                _ => 0,
            }),
{
    if !(0 <= i < tree.len() && 0 <= g < c.groups@.len()) {
        Seq::empty()
    } else {
        match tree[i] {
            Value::Object(members) => if !(0 <= k < members@.len()) {
                Seq::empty()
            } else {
                let child = members@[k].1;
                let head = match field(c.groups@[g].fields@, members@[k].0@) {
                    None => seq![
                        Finding {
                            code: if c.groups@[g].operators {
                                Code::FilterOperator
                            } else {
                                Code::FilterKey
                            },
                            node: child,
                        },
                    ],
                    Some(shape) => if i < child && child < tree.len() {
                        problems(tree, c, child as int, shape)
                    } else {
                        seq![Finding { code: Code::FilterValue, node: child }]
                    },
                };
                head + member_problems(tree, c, i, g, k + 1)
            },
            _ => Seq::empty(),
        }
    }
}

/// The findings of node `i` as a value of `shape`.
pub open spec fn problems(tree: Seq<Value>, c: Catalogue, i: int, shape: Shape) -> Seq<Finding>
    decreases tree.len() - i, 4int, 0int,
{
    match shape {
        Shape::One(item) => item_problems(tree, c, i, item),
        Shape::List(item) => list_shape_problems(tree, c, i, item, Code::FilterValue),
        Shape::Groups(g) => list_shape_problems(tree, c, i, Item::Object(g), Code::Filter),
    }
}

/// The findings of node `i` as a list of `item`s; `code` when it is no list or empty.
pub open spec fn list_shape_problems(
    tree: Seq<Value>,
    c: Catalogue,
    i: int,
    item: Item,
    code: Code,
) -> Seq<Finding>
    decreases tree.len() - i, 3int, 0int,
{
    let bad = seq![Finding { code, node: i as usize }];
    if !(0 <= i < tree.len()) {
        bad
    } else {
        match tree[i] {
            Value::List(items) => if items@.len() == 0 {
                bad
            } else {
                list_problems(tree, c, i, item, 0)
            },
            _ => bad,
        }
    }
}

/// The findings of the items of the list at `i`, from the `k`th on.
pub open spec fn list_problems(tree: Seq<Value>, c: Catalogue, i: int, item: Item, k: int) -> Seq<
    Finding,
>
    decreases
            tree.len() - i,
            0int,
            (match tree[i] {
                Value::List(items) => items@.len() - k,
                _ => 0,
            }),
{
    if !(0 <= i < tree.len()) {
        Seq::empty()
    } else {
        match tree[i] {
            Value::List(items) => if !(0 <= k < items@.len()) {
                Seq::empty()
            } else {
                let child = items@[k];
                let head = if i < child && child < tree.len() {
                    item_problems(tree, c, child as int, item)
                } else {
                    seq![Finding { code: Code::FilterValue, node: child }]
                };
                head + list_problems(tree, c, i, item, k + 1)
            },
            _ => Seq::empty(),
        }
    }
}

/// No finding is an error.
pub open spec fn no_error(f: Seq<Finding>) -> bool {
    forall|k: int| 0 <= k < f.len() ==> (#[trigger] f[k]).code == Code::ValueOpen
}

// ---- The findings hold no error exactly when the tree is valid ----
proof fn lemma_no_error_add(a: Seq<Finding>, b: Seq<Finding>)
    ensures
        no_error(a + b) <==> no_error(a) && no_error(b),
{
    if no_error(a + b) {
        assert forall|k: int| 0 <= k < a.len() implies (#[trigger] a[k]).code
            == Code::ValueOpen by {
            assert((a + b)[k] == a[k]);
        }
        assert forall|k: int| 0 <= k < b.len() implies (#[trigger] b[k]).code
            == Code::ValueOpen by {
            assert((a + b)[a.len() + k] == b[k]);
        }
    }
}

proof fn lemma_single(code: Code, node: usize)
    ensures
        no_error(seq![Finding { code, node }]) <==> code == Code::ValueOpen,
{
    assert(seq![Finding { code, node }][0].code == code);
}

proof fn lemma_item(tree: Seq<Value>, c: Catalogue, i: int, item: Item)
    ensures
        no_error(item_problems(tree, c, i, item)) <==> valid_item(tree, c, i, item),
    decreases tree.len() - i, 2int, 0int,
{
    lemma_single(Code::FilterValue, i as usize);
    lemma_single(Code::ValueOpen, i as usize);
    if 0 <= i < tree.len() {
        if let Item::Object(g) = item {
            lemma_object(tree, c, i, g as int);
        }
    }
}

proof fn lemma_object(tree: Seq<Value>, c: Catalogue, i: int, g: int)
    ensures
        no_error(object_problems(tree, c, i, g)) <==> valid_object(tree, c, i, g),
    decreases tree.len() - i, 1int, 0int,
{
    lemma_single(Code::Filter, i as usize);
    if 0 <= i < tree.len() && 0 <= g < c.groups@.len() {
        if let Value::Object(members) = tree[i] {
            if members@.len() > 0 {
                lemma_members(tree, c, i, g, 0);
            }
        }
    }
}

proof fn lemma_members(tree: Seq<Value>, c: Catalogue, i: int, g: int, k: int)
    requires
        0 <= i < tree.len(),
        0 <= g < c.groups@.len(),
        tree[i] is Object,
        0 <= k,
    ensures
        no_error(member_problems(tree, c, i, g, k)) <==> forall|j: int|
            k <= j < members_of(tree[i]).len() ==> valid_member(
                tree,
                c,
                i,
                g,
                #[trigger] members_of(tree[i])[j],
            ),
    decreases tree.len() - i, 0int, members_of(tree[i]).len() - k,
{
    let members = members_of(tree[i]);
    if k < members.len() {
        let child = members[k].1;
        let found = field(c.groups@[g].fields@, members[k].0@);
        let head = match found {
            None => seq![
                Finding {
                    code: if c.groups@[g].operators {
                        Code::FilterOperator
                    } else {
                        Code::FilterKey
                    },
                    node: child,
                },
            ],
            Some(shape) => if i < child && child < tree.len() {
                problems(tree, c, child as int, shape)
            } else {
                seq![Finding { code: Code::FilterValue, node: child }]
            },
        };
        assert(member_problems(tree, c, i, g, k) == head + member_problems(tree, c, i, g, k + 1));
        lemma_no_error_add(head, member_problems(tree, c, i, g, k + 1));
        lemma_single(Code::FilterOperator, child);
        lemma_single(Code::FilterKey, child);
        lemma_single(Code::FilterValue, child);
        if found is Some && i < child && child < tree.len() {
            lemma_shape(tree, c, child as int, found->Some_0);
        }
        assert(no_error(head) <==> valid_member(tree, c, i, g, members[k]));
        lemma_members(tree, c, i, g, k + 1);
    } else {
        assert(member_problems(tree, c, i, g, k) =~= Seq::<Finding>::empty());
    }
}

proof fn lemma_shape(tree: Seq<Value>, c: Catalogue, i: int, shape: Shape)
    ensures
        no_error(problems(tree, c, i, shape)) <==> valid_shape(tree, c, i, shape),
    decreases tree.len() - i, 4int, 0int,
{
    match shape {
        Shape::One(item) => lemma_item(tree, c, i, item),
        Shape::List(item) => lemma_list_shape(tree, c, i, item, Code::FilterValue),
        Shape::Groups(g) => lemma_list_shape(tree, c, i, Item::Object(g), Code::Filter),
    }
}

proof fn lemma_list_shape(tree: Seq<Value>, c: Catalogue, i: int, item: Item, code: Code)
    requires
        code != Code::ValueOpen,
    ensures
        no_error(list_shape_problems(tree, c, i, item, code)) <==> valid_list(tree, c, i, item),
    decreases tree.len() - i, 3int, 0int,
{
    lemma_single(code, i as usize);
    if 0 <= i < tree.len() {
        if let Value::List(items) = tree[i] {
            if items@.len() > 0 {
                lemma_list(tree, c, i, item, 0);
            }
        }
    }
}

proof fn lemma_list(tree: Seq<Value>, c: Catalogue, i: int, item: Item, k: int)
    requires
        0 <= i < tree.len(),
        tree[i] is List,
        0 <= k,
    ensures
        no_error(list_problems(tree, c, i, item, k)) <==> forall|j: int|
            k <= j < items_of(tree[i]).len() ==> i < (#[trigger] items_of(tree[i])[j]) < tree.len()
                && valid_item(tree, c, items_of(tree[i])[j] as int, item),
    decreases tree.len() - i, 0int, items_of(tree[i]).len() - k,
{
    let items = items_of(tree[i]);
    if k < items.len() {
        let child = items[k];
        let head = if i < child && child < tree.len() {
            item_problems(tree, c, child as int, item)
        } else {
            seq![Finding { code: Code::FilterValue, node: child }]
        };
        assert(list_problems(tree, c, i, item, k) == head + list_problems(tree, c, i, item, k + 1));
        lemma_no_error_add(head, list_problems(tree, c, i, item, k + 1));
        lemma_single(Code::FilterValue, child);
        if i < child && child < tree.len() {
            lemma_item(tree, c, child as int, item);
        }
        lemma_list(tree, c, i, item, k + 1);
    } else {
        assert(list_problems(tree, c, i, item, k) =~= Seq::<Finding>::empty());
    }
}

} // verus!
