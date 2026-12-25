//! The frame by itself: every builder makes what the module's checker takes, and
//! the last step lets nothing through that does not keep its query.
#![expect(
    clippy::unwrap_used,
    clippy::too_many_lines,
    reason = "a test, and a list of every part"
)]

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_lower::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Duration, Fill, Frame, From, Json, Keys,
    Limit, Op, Order, Plan, Predicate, Reach, Sequence, Step, Term, Via, Why, copy, int, object,
};
use opentide_lower::profile::{Given, Lowers, Profile, Status, Template, asks, fill};
use opentide_lower::seal::{self, Broken, Connective, Guide, Hint, Outline, Shape};
use opentide_lower::session::Session;
use opentide_lower::words::*;
use opentide_mir::{Kind as Is, read_text};

static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[r#"
profile = "toy/1"
language = "toy"

[[open]]
name = "limit"
reason = "Nobody says."

[[open]]
name = "past"
reason = "Nobody says either."

[[row]]
of = "function"
names = ["lower", "LOWER"]
takes = ["string"]
gives = "string"
term = '{"call": "lower", "args": [{"arg": 0}], "case": "ascii"}'
status = "documented"
source = "a page"

[[row]]
of = "conversion"
names = ["text"]
absent = "empty"
term = '{"call": "coalesce", "args": [{"call": "lower", "args": [{"arg": 0}], "case": "ascii"}, {"arg": 0}, {"const": ""}]}'
status = "documented"
source = "a page"

[[row]]
of = "function"
names = ["whois"]
box = { why = "closed", reads = "outside", same_answer = "never" }
status = "open"
source = "a page"
"#])
    .unwrap()
});

fn f(name: &str) -> Term {
    Term::field(name, None)
}
fn t(of: &str) -> Term {
    Term::text(of)
}
fn n(of: i64) -> Term {
    Term::constant(Constant::Int(of))
}
fn s(of: &str) -> String {
    of.to_owned()
}
fn eq(name: &str, value: Term) -> Predicate {
    Predicate::test(f(name), Op::Eq(None), vec![value], Truth::False)
}
fn by_time() -> Order {
    Order(vec![(
        f("time"),
        Choice::of(Dir::Asc),
        Choice::of(Place::First),
    )])
}

/// A value, to read in a failure.
fn shown(of: &Json) -> String {
    let all = |of: Vec<String>| of.join(",");
    match &of.kind {
        Is::Null => s("null"),
        Is::Bool(b) => b.to_string(),
        Is::Int(n) => n.to_string(),
        Is::Real(bits) => f64::from_bits(*bits).to_string(),
        Is::Huge(_, digits) => digits.clone(),
        Is::Str(text) => format!("{text:?}"),
        Is::List(items) => format!("[{}]", all(items.iter().map(shown).collect())),
        Is::Object(members) => format!(
            "{{{}}}",
            all(members
                .iter()
                .map(|(k, v)| format!("{k:?}:{}", shown(v)))
                .collect())
        ),
    }
}

/// The module a plan makes, or why it makes none.
fn module_of(plan: Plan) -> Option<String> {
    Session::new(&PROFILE, "a query")
        .finish(plan)
        .unwrap()
        .gave_up
}

#[test]
fn every_plan_a_builder_makes_is_well_formed() {
    let source = || Plan::source(&[s("T")]);
    let limit = || PROFILE.unknown("limit");
    let every: Vec<(&str, Plan)> = vec![
        ("source", source()),
        (
            "sources",
            Plan::source(&[s("T"), s("U")]).clock(Clock::Arrived),
        ),
        ("all of it", source().window_of(Reach::All)),
        (
            "a window",
            source().window_of(Reach::Between(
                Term::call(
                    "subtract",
                    vec![
                        Term::now(),
                        Term::constant(Constant::Duration(Duration::seconds(3600))),
                    ],
                ),
                Term::now(),
            )),
        ),
        ("reference", Plan::reference("list", vec![s("ip")])),
        (
            "alerts",
            Plan::alerts("9f5b1c1e-6b43-4b0f-8a37-0c8de0a0f111"),
        ),
        (
            "values",
            Plan::values(vec![s("a")], vec![vec![n(1)], vec![t("x")]]),
        ),
        ("filter", source().filter(eq("a", n(1))).from(From::Engine)),
        ("map", source().map(vec![(s("b"), f("a"))])),
        (
            "project",
            source().project(vec![(s("b"), f("a"))], vec![s("a")]),
        ),
        ("without", source().without(vec![s("a")])),
        (
            "expand",
            source().expand(
                vec![(s("a"), s("b"))],
                DropKeep::Keep,
                DropKeep::Drop,
                Maps::Entries,
            ),
        ),
        (
            "hop",
            source().hop(
                f("time"),
                Limit::stated(Duration::seconds(600)),
                Limit::by(From::Default, Duration::seconds(60)),
                "from",
                "to",
            ),
        ),
        ("union", Plan::union(vec![source(), source()])),
        (
            "group",
            source()
                .group(
                    Keys::by(vec![(s("k"), f("a"))], MissingKey::Same),
                    vec![
                        Aggregate::new("n", Agg::Rows),
                        Aggregate::new("c", Agg::Count(f("b"))).only(eq("a", n(1))),
                        Aggregate::new("d", Agg::Distinct(f("b"))).estimate(None),
                        Aggregate::new("s", Agg::Sum(f("b"))),
                        Aggregate::new("avg", Agg::Avg(f("b"))),
                        Aggregate::new("min", Agg::Min(f("b"))),
                        Aggregate::new("max", Agg::Max(f("b"))),
                        Aggregate::new("sd", Agg::Stdev(f("b"), Over::Sample, OfOne::Zero)),
                        Aggregate::new("v", Agg::Variance(f("b"), Over::Population, OfOne::Zero)),
                        Aggregate::new(
                            "p",
                            Agg::Percentile(f("b"), int(95), Choice::of(Method::Nearest)),
                        ),
                        Aggregate::new("f", Agg::First(f("b"), Choice::of(by_time()))),
                        Aggregate::new("l", Agg::Last(f("b"), Choice::of(by_time()))),
                        Aggregate::new("any", Agg::Any(f("b"))),
                        Aggregate::new("list", Agg::List(f("b"))),
                        Aggregate::new("set", Agg::Set(f("b"))),
                    ],
                    OnEmpty::None,
                )
                .at_most(
                    Limit::any(&limit(), Some(1000)),
                    Choice::open(
                        &PROFILE.unknown("past"),
                        PastGroups::Whole,
                        PastGroups::Partial,
                    ),
                ),
        ),
        (
            "group of all",
            source().group(
                Keys::None,
                vec![Aggregate::new("n", Agg::Rows)],
                OnEmpty::Row,
            ),
        ),
        (
            "window",
            source().window(
                Keys::by(vec![f("a")], MissingKey::Drop),
                by_time(),
                Frame::Rows(None, Some(0)),
                vec![
                    Aggregate::new("i", Agg::RowNumber),
                    Aggregate::new("r", Agg::Rank),
                    Aggregate::new("before", Agg::Lag(f("b"), 1)),
                    Aggregate::new("after", Agg::Lead(f("b"), 1)),
                ],
            ),
        ),
        (
            "scan",
            source().scan(
                Keys::None,
                by_time(),
                vec![(s("sofar"), n(0))],
                vec![(eq("a", n(1)), vec![(s("sofar"), n(1))])],
                Predicate::literal(Truth::True),
            ),
        ),
        (
            "fill",
            source().fill(Fill {
                keys: Vec::new(),
                axis: s("time"),
                from: Term::edge(true),
                to: Term::edge(false),
                step: opentide_lower::form::text("1h"),
                set: vec![(s("n"), n(0))],
                on_empty: OnEmpty::None,
            }),
        ),
        (
            "keep",
            source()
                .keep(Limit::stated(10), Keys::None, by_time())
                .past(PastKeep::Fail)
                .ties(KeepTies::All),
        ),
        (
            "keep, in no order",
            source().keep(
                Limit::stated(1),
                Keys::by(vec![f("a")], MissingKey::Same),
                Order::default(),
            ),
        ),
        (
            "join",
            Plan::join(
                JoinKind::Left,
                source(),
                Plan::source(&[s("U")]),
                Keys::by(vec![(f("a"), f("b"))], MissingKey::Drop),
            )
            .renamed(vec![(s("a"), s("a1"))])
            .clash(Clash::Left),
        ),
        (
            "sequence",
            Plan::sequence(
                vec![
                    Step::new("one", source(), vec![f("a")]),
                    Step::new("none", source(), vec![f("a")])
                        .only(eq("b", n(1)))
                        .forbidden(),
                    Step::new("two", source(), vec![f("a")]),
                ],
                Sequence {
                    order: by_time(),
                    ties: Choice::any(&limit()),
                    within: Some((
                        Limit::stated(Duration::seconds(60)),
                        Choice::of(Edge::Stays),
                    )),
                    pick: Choice::of(PickKind::Every),
                    missing_key: Some(Choice::of(MissingKey::Drop)),
                },
            ),
        ),
        (
            "apply",
            source()
                .apply(
                    vec![(s("p"), f("a"))],
                    Plan::source(&[s("U")]).filter(eq("b", Term::param("p"))),
                    true,
                )
                .runs(Limit::by(From::Engine, 5), PastApply::Cut),
        ),
        (
            "box",
            Plan::boxed(
                Boxed::new(
                    "a call",
                    Why::Closed,
                    vec![
                        Argument::Row,
                        Argument::Of(n(1)),
                        Argument::Named(s("k"), n(2)),
                    ],
                ),
                vec![source()],
                BoxRows::Each,
            )
            .sets(vec![s("c")]),
        ),
        ("write", source().write("elsewhere")),
    ];
    for (name, plan) in every {
        assert_eq!(module_of(plan), None, "{name}");
    }
}

#[test]
fn every_test_and_term_a_builder_makes_is_well_formed() {
    let why = PROFILE.unknown("limit");
    let case = || Choice::of(Case::Ascii);
    let compare = |op| Predicate::test(f("a"), op, vec![t("x")], Truth::False);
    let tests = vec![
        compare(Op::Eq(Some(case()))),
        compare(Op::Prefix(case())),
        compare(Op::Suffix(case())),
        compare(Op::Contains(Choice::open(&why, Case::Ascii, Case::Simple))),
        compare(Op::Glob(case(), Wildcards::Star)),
        compare(Op::Regex(case(), Dialect::Re2, "s", Span::Part)),
        compare(Op::Word(
            case(),
            Choice::of("letters_digits"),
            WordPart::Whole,
        ))
        .negated()
        .written("!has"),
        Predicate::test(f("a"), Op::Cidr, vec![t("10.0.0.0/8")], Truth::Unknown),
        Predicate::test(f("a"), Op::Lt, vec![n(1)], Truth::Unknown),
        Predicate::test(f("a"), Op::Le, vec![n(1)], Truth::Unknown),
        Predicate::test(f("a"), Op::Gt, vec![n(1)], Truth::Unknown),
        Predicate::test(f("a"), Op::Ge, vec![n(1)], Truth::Unknown),
        eq("a", n(1))
            .both_missing(Truth::True)
            .matching(Quantor::Any)
            .converted(As::Number)
            .elements(Elements::Any),
        Predicate::all(vec![eq("a", n(1)), eq("b", n(1))]),
        Predicate::some_of(vec![eq("a", n(1)), eq("b", n(1))]),
        Predicate::not(eq("a", n(1))),
        Predicate::settle(eq("a", n(1))),
        Predicate::literal(Truth::Unknown),
        Predicate::present(f("a")),
        Predicate::truth(f("a")),
        Predicate::some(
            f("a"),
            "x",
            Predicate::test(Term::element("x"), Op::Eq(None), vec![n(1)], Truth::False),
        ),
        Predicate::every(f("a"), "x", Predicate::present(Term::element("x"))),
        Predicate::open(&why, eq("a", n(1)), eq("a", n(2))),
    ];
    let mut list = Vec::new();
    for test in tests {
        let what = shown(test.draft());
        list.push(test.again());
        let plan = Plan::source(&[s("T")]).filter(test);
        assert_eq!(module_of(plan), None, "{what}");
    }
    let terms = vec![
        Term::constant(Constant::Missing),
        Term::constant(Constant::Bool(true)),
        Term::constant(Constant::Real(1.5)),
        Term::constant(Constant::Time(0)),
        Term::constant(Constant::Duration(Duration::seconds(5))),
        Term::constant(Constant::Ip(s("::1"))),
        Term::constant(Constant::Json(read_text("[1, {\"a\": null}]").unwrap())),
        Term::choose(vec![(eq("a", n(1)), t("x"))], Some(t("y"))),
        Term::bool(eq("a", n(1))),
        Term::scalar(Plan::source(&[s("T")]), "a"),
        Term::row(),
        Term::boxed(Boxed::new("f", Why::Dynamic, vec![])),
        Term::open(&why, n(1), n(2)),
        Term::any(&why),
    ];
    for term in terms {
        let what = shown(term.draft());
        let plan = Plan::source(&[s("T")]).map(vec![(s("x"), term)]);
        assert_eq!(module_of(plan), None, "{what}");
    }
}

/// `a and b`, at `0..1` and `6..7` of a text of seven bytes.
fn chain() -> (Json, Outline) {
    let at = ByteSpan::new;
    let of = Predicate::all(vec![
        eq("a", n(1)).at(at(0, 1), &[]),
        eq("b", n(1)).at(at(6, 7), &[]),
    ])
    .at(at(0, 7), &[]);
    let main = Plan::source(&[s("T")]).filter(of).at(at(0, 7), &[]);
    let draft = object(vec![
        ("mir", opentide_lower::form::text("1.0")),
        ("language", opentide_lower::form::text("toy")),
        ("profile", opentide_lower::form::text("toy/1")),
        ("plans", object(vec![("main", main.draft().again())])),
        (
            "alert",
            Json {
                at: 0,
                kind: Is::Null,
            },
        ),
    ]);
    let outline = Outline {
        shapes: vec![Shape {
            at: (0, 7),
            what: Connective::All,
            of: vec![(0, 1), (6, 7)],
        }],
        stages: vec![(0, 7)],
        aside: Vec::new(),
    };
    (draft, outline)
}

/// The check of a draft, with the guide that every lowering gives it.
fn seal(draft: Json, outline: &Outline, len: usize) -> Result<opentide_mir::Checked, Broken> {
    let guide = Guide::of(&draft, outline);
    seal::seal(draft, outline, &guide, len)
}

trait Again {
    fn again(&self) -> Json;
}
impl Again for Json {
    fn again(&self) -> Json {
        copy(self)
    }
}

#[test]
fn a_draft_that_keeps_its_query_is_a_module() {
    let (draft, outline) = chain();
    assert!(seal(draft, &outline, 7).is_ok());
}

#[test]
fn a_span_past_the_text_is_refused() {
    let (draft, outline) = chain();
    assert!(matches!(seal(draft, &outline, 6), Err(Broken::Span)));
}

#[test]
fn a_connective_that_is_not_as_written_is_refused() {
    type Change = fn(&mut Shape);
    let changes: [(&str, Change); 6] = [
        ("another connective", |s| s.what = Connective::Any),
        ("a negation", |s| s.what = Connective::Not),
        ("another order", |s| s.of.reverse()),
        ("a part more", |s| s.of.push((6, 7))),
        ("a part less", |s| {
            s.of.pop();
        }),
        ("another place", |s| s.at = (0, 6)),
    ];
    for (what, change) in changes {
        let (draft, mut outline) = chain();
        change(&mut outline.shapes[0]);
        assert!(
            matches!(seal(draft, &outline, 7), Err(Broken::Shape(_))),
            "{what}"
        );
        // Unless the lowering says that it took that part of the query out.
        let (draft, mut outline) = chain();
        change(&mut outline.shapes[0]);
        outline.aside.push((0, 7));
        assert!(seal(draft, &outline, 7).is_ok(), "{what}, left out");
    }
}

#[test]
fn a_stage_that_is_lost_is_refused() {
    let (draft, mut outline) = chain();
    outline.stages.push((2, 5));
    assert!(matches!(
        seal(draft, &outline, 7),
        Err(Broken::Stage((2, 5)))
    ));
}

/// A guide only says where to look: none makes a module of a draft that has
/// lost something, and one that points elsewhere has a good draft refused.
#[test]
fn no_guide_lets_a_loss_through() {
    let mut hints: Vec<Hint> = (0..8)
        .chain([usize::MAX])
        .flat_map(|n| [Hint::Part(n), Hint::Aside(n)])
        .collect();
    hints.push(Hint::Nowhere);
    let mut kept = 0;
    for &shape in &hints {
        for &stage in &hints {
            let guide = Guide {
                shapes: vec![shape],
                stages: vec![stage],
            };
            let (draft, outline) = chain();
            kept += usize::from(seal::seal(draft, &outline, &guide, 7).is_ok());
            let (draft, mut outline) = chain();
            outline.shapes[0].what = Connective::Any;
            outline.aside.push((1, 7));
            assert!(
                matches!(
                    seal::seal(draft, &outline, &guide, 7),
                    Err(Broken::Shape(_))
                ),
                "{guide:?}"
            );
            let (draft, mut outline) = chain();
            outline.stages[0] = (2, 5);
            assert!(seal::seal(draft, &outline, &guide, 7).is_err(), "{guide:?}");
        }
    }
    // The connective is one part. The stage is another, or that same place.
    assert_eq!(kept, 2);
    let (draft, outline) = chain();
    assert!(matches!(
        seal::seal(draft, &outline, &Guide::default(), 7),
        Err(Broken::Shape(_))
    ));
}

/// Each connective and stage is looked up, not looked for (#4979): with 40,000
/// of each, a search through all parts takes minutes.
#[test]
fn a_long_query_is_checked_in_step_with_its_length() {
    const MANY: usize = 40_000;
    let mut text = s("T");
    let mut session = Vec::new();
    let mut tests = Vec::new();
    for _ in 0..MANY {
        let from = text.len() + 1;
        text.push_str(" (a or b)");
        let (a, b) = (at(from + 1, from + 2), at(from + 6, from + 7));
        let whole = at(from + 1, from + 7);
        session.push((whole, [a, b]));
        tests.push(
            Predicate::some_of(vec![eq("a", n(1)).at(a, &[]), eq("b", n(1)).at(b, &[])])
                .at(whole, &[]),
        );
    }
    let mut lowering = Session::new(&PROFILE, &text);
    for (whole, of) in &session {
        lowering.connective(*whole, Connective::Any, of);
        lowering.stage(*whole);
    }
    let done = lowering
        .finish(Plan::source(&[s("T")]).filter(Predicate::all(tests)))
        .unwrap();
    assert_eq!(done.gave_up, None);
}

fn at(from: usize, to: usize) -> ByteSpan {
    ByteSpan::new(from, to)
}

#[test]
fn what_a_box_holds_is_not_lost() {
    let at = ByteSpan::new;
    let mut session = Session::new(&PROFILE, "T | a and b");
    session.stage(at(4, 11));
    session.connective(at(4, 11), Connective::All, &[at(4, 5), at(10, 11)]);
    let of = Boxed::new("a stage", Why::Unsupported, vec![]);
    let main = Plan::boxed(of, vec![Plan::source(&[s("T")])], BoxRows::Any).at(at(4, 11), &[]);
    assert_eq!(session.finish(main).unwrap().gave_up, None);
}

#[test]
fn a_part_may_stand_for_a_name() {
    let at = ByteSpan::new;
    let mut session = Session::new(&PROFILE, "let x = a; x and b");
    session.connective(at(11, 18), Connective::All, &[at(11, 12), at(17, 18)]);
    session.enter("x", at(11, 12), "query");
    let one = eq("a", n(1)).at(session.place(at(8, 9)), session.via());
    session.leave();
    let two = eq("b", n(1)).at(at(17, 18), session.via());
    let both = Predicate::all(vec![one, two]).at(at(11, 18), &[]);
    let done = session
        .finish(Plan::source(&[s("T")]).filter(both))
        .unwrap();
    assert_eq!(done.gave_up, None);
}

#[test]
fn a_definition_from_elsewhere_is_placed_at_its_call() {
    let at = ByteSpan::new;
    let mut session = Session::new(&PROFILE, "call");
    assert_eq!(session.place(at(9, 10)), at(9, 10));
    session.enter("call", at(0, 4), "a library");
    assert_eq!(session.place(at(90, 100)), at(0, 4));
    session.enter("inner", at(90, 100), "query");
    assert_eq!(session.place(at(1, 2)), at(0, 4));
    assert_eq!(
        session.via().last(),
        Some(&Via {
            name: s("inner"),
            at: Some(at(0, 4)),
            definition: s("query"),
        })
    );
    // What both calls read is of the first of them alone.
    let kept = session.step_out(1);
    assert_eq!(session.via().len(), 1);
    session.step_in(kept);
    assert_eq!(session.via().len(), 2);
    assert_eq!(session.place(at(1, 2)), at(0, 4));
    // What it leaves out is no part of this text.
    session.leave_out(at(1, 2), "no reason");
    session.leave();
    session.leave();
    assert_eq!(session.place(at(1, 2)), at(1, 2));
    let done = session.finish(Plan::source(&[s("T")])).unwrap();
    assert!(done.left_out.is_empty());
}

#[test]
fn a_lowering_that_loses_a_part_gives_the_query_as_a_box() {
    let mut session = Session::new(&PROFILE, "a or b");
    session.connective(
        ByteSpan::new(0, 6),
        Connective::Any,
        &[ByteSpan::new(0, 1), ByteSpan::new(5, 6)],
    );
    let done = session.finish(Plan::source(&[s("T")])).unwrap();
    assert_eq!(
        done.gave_up.as_deref(),
        Some("the draft does not keep `a or b`")
    );
    let main = &done.module.module().plans;
    assert_eq!(main.len(), 1);
}

#[test]
fn stages_without_end_still_make_a_module() {
    let mut session = Session::new(&PROFILE, "many");
    let mut plan = Plan::source(&[s("T")]);
    for _ in 0..1000 {
        plan = session.eased(plan.filter(eq("a", n(1))));
    }
    let done = session.finish(plan).unwrap();
    assert_eq!(done.gave_up, None);
    // A module nests 64 deep at the most, and an expression needs most of that.
    let depth = |text: &str| {
        text.chars()
            .fold((0_usize, 0_usize), |(now, most), c| match c {
                '{' | '[' => (now + 1, most.max(now + 1)),
                '}' | ']' => (now - 1, most),
                _ => (now, most),
            })
    };
    assert!(depth(&done.module.write()).1 < 24);
}

#[test]
fn a_row_fills_its_holes() {
    let row = PROFILE.row("function", "LOWER").unwrap();
    assert_eq!(row.status, Status::Documented);
    assert_eq!(row.takes, ["string"]);
    let Lowers::Term(template) = &row.lowers else {
        panic!("a term");
    };
    assert_eq!(asks(template).least, 1);
    let given = |term| Given { term, test: None };
    let filled = fill(template, &[given(f("a"))]).unwrap();
    assert_eq!(
        shown(&filled),
        r#"{"call":"lower","args":[{"field":"a"}],"case":"ascii"}"#
    );
    assert!(fill(template, &[]).is_none());
    // One more argument is another function: it is not passed over.
    assert!(fill(template, &[given(f("a")), given(f("b"))]).is_none());
}

#[test]
fn every_kind_of_hole_is_filled() {
    let row = |text: &str| Template::read(text).unwrap();
    let given = |term| Given { term, test: None };
    let all = || [given(f("a")), given(f("b")), given(f("c"))];
    // The arguments from one on, also where there are none.
    let rest = row(r#"{"call":"concat","args":[{"arg":0},{"args":1}],"n":[1,{"args":9}]}"#);
    assert_eq!(
        shown(&fill(&rest, &all()).unwrap()),
        r#"{"call":"concat","args":[{"field":"a"},{"field":"b"},{"field":"c"}],"n":[1]}"#
    );
    // The value of a constant, and nothing where it is none.
    let bare = row(r#"{"call":"bin","args":[],"width":{"bare":0}}"#);
    assert_eq!(
        shown(&fill(&bare, &[given(Term::text("5m"))]).unwrap()),
        r#"{"call":"bin","args":[],"width":"5m"}"#
    );
    assert!(fill(&bare, &[given(f("a"))]).is_none());
    // An argument as a predicate, and nothing where it is not given as one.
    let test = row(r#"{"not":{"test":0}}"#);
    let asked = [Given {
        term: f("a"),
        test: Some(Predicate::present(f("a"))),
    }];
    assert_eq!(
        shown(&fill(&test, &asked).unwrap()),
        r#"{"not":{"present":{"field":"a"}}}"#
    );
    assert!(fill(&test, &[given(f("a"))]).is_none());
    // What only looks like a hole is written as it is.
    for text in [r#"{"arg":"0"}"#, r#"{"arg":-1}"#, r#"{"arg":0,"as":1}"#] {
        assert_eq!(shown(&fill(&row(text), &[]).unwrap()), text);
    }
}

#[test]
fn what_a_row_asks_for() {
    let of =
        asks(&Template::read(r#"[{"arg":1},{"x":{"test":3}},{"test":0},{"bare":2}]"#).unwrap());
    assert_eq!((of.tests, of.least, of.rest), (vec![3, 0], 4, false));
    let of = asks(&Template::read(r#"{"args":[{"arg":0},{"args":1}]}"#).unwrap());
    assert_eq!((of.tests, of.least, of.rest), (vec![], 1, true));
}

#[test]
fn an_argument_is_written_once_from_25_parts_and_two_holes_on() {
    let read = |term: &str| {
        let row = format!(
            "profile = \"toy/1\"\nlanguage = \"toy\"\n[[row]]\nof = \"function\"\n\
             names = [\"f\"]\nabsent = \"empty\"\nstatus = \"open\"\nsource = \"\"\n{term}\n"
        );
        Profile::read(&[&row])
    };
    let once = |profile: &Profile, items: i64| {
        // An object, its member and the list in it, and the items.
        let list = (0..items).map(opentide_lower::form::int).collect();
        let term = Term::from_json(object(vec![("const", opentide_lower::form::list(list))]));
        let row = profile.row("function", "f").unwrap();
        let of = row.fill(&[Given { term, test: None }]).unwrap();
        shown(&of).contains("list_map")
    };
    let twice = read(r#"term = '{"call":"concat","args":[{"arg":0},{"arg":0}]}'"#).unwrap();
    assert!(!once(&twice, 22));
    assert!(once(&twice, 23));
    let single = read(r#"term = '{"call":"concat","args":[{"arg":0}]}'"#).unwrap();
    assert!(!once(&single, 23));
    // A list's element is no predicate.
    let test = read(r#"test = '{"any":[{"test":0},{"test":0}]}'"#).err();
    assert!(test.unwrap().0.contains("`absent`"));
}

#[test]
fn a_large_argument_is_written_once() {
    let row = PROFILE.row("conversion", "text").unwrap();
    let mut term = f("a");
    for _ in 0..100 {
        let given = [Given { term, test: None }];
        term = Term::from_json(row.fill(&given).unwrap());
    }
    let size = shown(term.draft()).len();
    assert!(size < 100 * 400, "{size}");
    let plan = Plan::source(&[s("T")]).map(vec![(s("x"), term)]);
    // Too deep for a module, which is said, and not a panic.
    assert!(module_of(plan).is_some());
}

#[test]
fn a_row_that_doubles_its_argument_does_not_fill_the_machine() {
    let twice = Template::read(r#"{"call":"concat","args":[{"arg":0},{"arg":0}]}"#).unwrap();
    let mut term = f("a");
    let mut times = 0;
    while let Some(next) = fill(
        &twice,
        &[Given {
            term: term.again(),
            test: None,
        }],
    ) {
        term = Term::from_json(next);
        times += 1;
        assert!(times < 40);
    }
    assert!(times > 5);
}

#[test]
fn a_profile_says_what_is_wrong_with_it() {
    let head = "profile = \"toy/1\"\nlanguage = \"toy\"\n";
    let row = "[[row]]\nof = \"function\"\nnames = [\"f\"]\nstatus = \"open\"\nsource = \"\"\n";
    let wrong = |text: &str| {
        Profile::read(&[text])
            .err()
            .map(|w| w.0)
            .unwrap_or_default()
    };
    assert!(wrong(&format!("{head}{row}")).contains("a row has one of"));
    assert!(wrong(&format!("{head}{row}term = '1'\ncode = 'x'")).contains("a row has one of"));
    assert!(wrong(&format!("{head}{row}term = '{{'")).contains("no JSON"));
    let one = format!("{row}code = 'x'\n");
    assert!(wrong(&format!("{head}{one}{one}")).contains("two rows are of `f`"));
    assert!(wrong("").contains("profile"));
    let other = head.replace("toy/1", "toy/2");
    let two = Profile::read(&[head, &other]).err().map(|w| w.0);
    assert_eq!(two.as_deref(), Some("`toy/1` and `toy/2` are two profiles"));
}
