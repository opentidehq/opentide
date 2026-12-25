//! The parsing toolkit (`opentide-parse`) under grammars no language has (#4294).
//!
//! The language targets reach the toolkit only through correct grammars, which
//! never stall, leave no token unconsumed, build one root and open few nodes.
//! What the toolkit does for the others is its promise to all of them, so this
//! target drives it directly: its tokens, errors and guards are held to a
//! reference of its documented rules. How the nodes nest is held to the depth
//! limit, and to what `Parse::depth` says. A node closed while nodes opened
//! after it are open counts the parse in `repairs`, and only such a node.
//! The first byte picks the part:
//!
//! | Byte % 3 | Part |
//! |---|---|
//! | 0 | a [`Parser`] under drawn calls, then [`build`] (`grammar`) |
//! | 1 | [`tile`] on lexemes that tile the source, and on the same less one (`tiles`) |
//! | 2 | [`quoted_body`] under a drawn rule, from any byte (`quotes`) |
//!
//! Every draw is one byte (a count of nodes is two), so a seed is written by hand.

use arbitrary::{Result, Unstructured};
use opentide_parse::rowan::{GreenNodeData, NodeOrToken, SyntaxKind, TextRange, TextSize};
use opentide_parse::{
    ByteSet, CompletedMarker, ErrorKind, Escape, Grammar, Input, Lexeme, MAX_TREE_DEPTH, Marker,
    Parser, QuoteRule, TREE_BUDGET, TokenKind, TokenSet, build, quoted_body, repairs, tile,
};

use crate::Target;

/// The toolkit's target.
pub const TARGETS: &[Target] = &[Target {
    name: "toolkit",
    format: 2,
    run: toolkit,
}];

const SPACE: SyntaxKind = SyntaxKind(0);
const WORD: SyntaxKind = SyntaxKind(1);
const MARK: SyntaxKind = SyntaxKind(2);
/// What a word is consumed as when the grammar says so.
const KEYWORD: SyntaxKind = SyntaxKind(3);
const EOF: SyntaxKind = SyntaxKind(4);
const ERROR: SyntaxKind = SyntaxKind(5);
const NODE: SyntaxKind = SyntaxKind(6);

/// The most characters of a drawn source, and calls of a drawn grammar.
const CHARS: u8 = 48;
const CALLS: usize = 256;
/// The nodes a parser holds open: past it none opens ("room is left for the
/// error node a repair wraps around the tree", and the root's parent).
const OPEN_CAP: usize = MAX_TREE_DEPTH - 2;

fn toolkit(u: &mut Unstructured<'_>) -> Result<()> {
    match u.arbitrary::<u8>()? % 3 {
        0 => grammar(u),
        1 => tiles(u),
        _ => quotes(u),
    }
}

/// A source of drawn characters, one lexeme each.
fn source(u: &mut Unstructured<'_>) -> Result<(String, Vec<Lexeme>)> {
    let count = u.arbitrary::<u8>()? % CHARS;
    let mut text = String::new();
    let mut lexemes = Vec::new();
    for _ in 0..count {
        let (c, kind) = match u.arbitrary::<u8>()? % 8 {
            0 => ('w', WORD),
            1 => (' ', SPACE),
            2 => ('"', MARK),
            3 => ('\\', MARK),
            4 => ('\'', MARK),
            5 => ('\n', SPACE),
            6 => ('é', WORD),
            _ => ('x', WORD),
        };
        let start = TextSize::of(text.as_str());
        text.push(c);
        lexemes.push(Lexeme {
            kind,
            range: TextRange::new(start, TextSize::of(text.as_str())),
        });
    }
    Ok((text, lexemes))
}

/// What the parser's documentation says of its state: the fuel, the nesting
/// and the errors it records.
struct Model {
    /// The kind each significant token is lexed as.
    kinds: Vec<SyntaxKind>,
    /// The kind each consumed one was given.
    consumed: Vec<SyntaxKind>,
    /// Look-ups left, and what a token consumed refills them to.
    fuel: (u32, u32),
    stalled: bool,
    /// The levels entered, and the most there may be.
    depth: (u32, u32),
    /// Whether a guard has fired: no error is recorded after it.
    silent: bool,
    syntax: usize,
    too_deep: usize,
    stalls: usize,
}

impl Model {
    /// A look-up at the `n`th token ahead.
    fn nth(&mut self, n: usize) -> SyntaxKind {
        if self.fuel.0 == 0 {
            self.stalled = true;
            return EOF;
        }
        self.fuel.0 -= 1;
        *self.kinds.get(self.consumed.len() + n).unwrap_or(&EOF)
    }

    /// A call that may record: the stall is said once, unless a guard fired before.
    fn note_stall(&mut self) {
        if self.stalled && !self.silent {
            self.stalls += 1;
            self.silent = true;
        }
    }

    fn bump_as(&mut self, kind: SyntaxKind) {
        self.note_stall();
        if !self.stalled && self.consumed.len() < self.kinds.len() {
            self.consumed.push(kind);
            self.fuel.0 = self.fuel.1;
        }
    }

    fn bump(&mut self) {
        let kind = self.nth(0);
        self.bump_as(kind);
    }

    fn error(&mut self) {
        self.note_stall();
        self.syntax += usize::from(!self.silent);
    }

    /// The nesting guard: one error, and the rest of the input consumed.
    fn stop(&mut self) {
        if self.silent {
            return;
        }
        self.too_deep += 1;
        // The end is found by counting: it takes no look-up.
        while !self.stalled && self.consumed.len() < self.kinds.len() {
            self.bump();
        }
        self.silent = true;
    }

    /// A node asked for with `open` open: whether it opens.
    fn start(&mut self, open: usize) -> bool {
        self.note_stall();
        if open >= OPEN_CAP {
            self.stop();
        }
        open < OPEN_CAP
    }

    fn enter(&mut self, open: usize) -> bool {
        self.note_stall();
        self.depth.0 += 1;
        let refused = self.depth.0 > self.depth.1 || open >= TREE_BUDGET;
        if refused {
            self.stop();
        }
        !refused
    }
}

/// A grammar of drawn calls, beside the model.
struct Run<'i> {
    parser: Parser<'i>,
    model: Model,
    /// The nodes open, innermost last, and those refused (their markers hold none).
    open: Vec<Marker>,
    refused: Vec<Marker>,
    /// The node closed last.
    closed: Option<CompletedMarker>,
    /// Every node opened: below the budget, no `precede` is refused for it.
    opened: usize,
    /// The tokens consumed when a node first closed, and when one first closed
    /// with none open around it. If it is the root, its close takes the tokens
    /// left, as they were lexed.
    closed_at: Option<usize>,
    root_closed_at: Option<usize>,
    /// Whether a node was abandoned: one closed inside it may be the root.
    abandoned: bool,
}

impl Run<'_> {
    fn start(&mut self) -> bool {
        let opens = self.model.start(self.open.len());
        let marker = self.parser.start();
        if opens {
            self.open.push(marker);
            self.opened += 1;
        } else {
            self.refused.push(marker);
        }
        opens
    }

    /// Closes the open node at `at`: completed, or abandoned. Those opened
    /// after it go with it, a grammar's misuse, which the parse counts.
    fn close(&mut self, at: usize, abandon: bool) {
        // Their markers are kept, to be dropped with the refused ones.
        let above = self.open.split_off(at + 1);
        let misused = !above.is_empty();
        self.refused.extend(above);
        let Some(marker) = self.open.pop() else {
            return;
        };
        let before = repairs();
        if abandon {
            marker.abandon(&mut self.parser);
            self.abandoned = true;
        } else {
            self.closed = Some(marker.complete(&mut self.parser, NODE));
            let consumed = self.model.consumed.len();
            self.closed_at.get_or_insert(consumed);
            if self.open.is_empty() {
                self.root_closed_at.get_or_insert(consumed);
            }
        }
        assert_eq!(
            repairs() - before,
            usize::from(misused),
            "the repairs a closed node counts, with nodes left open in it: {misused}"
        );
    }

    fn call(&mut self, call: u8, u: &mut Unstructured<'_>) -> Result<()> {
        match call % 13 {
            0 => {
                self.start();
            }
            1 | 2 => {
                if let Some(at) = self.open.len().checked_sub(1) {
                    self.close(at, call % 13 == 2);
                }
            }
            3 => {
                self.model.bump();
                self.parser.bump();
            }
            4 => {
                self.model.bump_as(KEYWORD);
                self.parser.bump_as(KEYWORD);
            }
            5 => {
                let ahead = usize::from(u.arbitrary::<u8>()? % 4);
                assert_eq!(
                    self.parser.nth(ahead),
                    self.model.nth(ahead),
                    "the token {ahead} ahead"
                );
            }
            6 => {
                self.model.error();
                self.parser.error("drawn");
            }
            7 => {
                // Around a node that can no longer be wrapped, it opens a plain one.
                if let Some(closed) = self.closed.filter(|_| self.opened < TREE_BUDGET - 1) {
                    self.model.note_stall();
                    self.open.push(closed.precede(&mut self.parser));
                    self.opened += 1;
                }
            }
            8 => {
                assert_eq!(
                    self.parser.enter(),
                    self.model.enter(self.open.len()),
                    "a level entered"
                );
            }
            9 => {
                self.parser.exit();
                self.model.depth.0 = self.model.depth.0.saturating_sub(1);
            }
            11 | 12 => {
                if !self.open.is_empty() {
                    let at = usize::from(u.arbitrary::<u8>()?) % self.open.len();
                    self.close(at, call % 13 == 12);
                }
            }
            _ => {
                let nodes = u.arbitrary::<u16>()? % 4_200;
                for _ in 0..nodes {
                    if !self.start() {
                        break;
                    }
                }
            }
        }
        assert_eq!(
            self.parser.stalled(),
            self.model.stalled,
            "whether the parser has stalled, after call {}",
            call % 13
        );
        Ok(())
    }
}

/// How deep the tree is (the root is 1), and its tokens in order.
fn read(root: &GreenNodeData) -> (usize, Vec<(SyntaxKind, String)>) {
    let mut deepest = 1;
    let mut tokens = Vec::new();
    let mut open = vec![root.children()];
    while let Some(children) = open.last_mut() {
        match children.next() {
            Some(NodeOrToken::Node(node)) => {
                open.push(node.children());
                deepest = deepest.max(open.len());
            }
            Some(NodeOrToken::Token(token)) => tokens.push((token.kind(), token.text().to_owned())),
            None => {
                open.pop();
            }
        }
    }
    (deepest, tokens)
}

/// The tree's `tokens` are the source's lexemes, in order: trivia as it was
/// lexed, a token as it was consumed (as it was lexed, if it was not). From the
/// `sure`th on, a root's close may have taken it before it was consumed.
fn held(
    tokens: &[(SyntaxKind, String)],
    source: &str,
    lexemes: &[Lexeme],
    consumed: &[SyntaxKind],
    sure: usize,
) {
    let texts: Vec<&str> = tokens.iter().map(|(_, text)| text.as_str()).collect();
    let lexed: Vec<&str> = lexemes
        .iter()
        .map(|lexeme| {
            source
                .get(std::ops::Range::<usize>::from(lexeme.range))
                .unwrap_or_default()
        })
        .collect();
    assert_eq!(texts, lexed, "the tree's text");
    let mut significant = 0;
    for ((got, text), Lexeme { kind, .. }) in tokens.iter().zip(lexemes) {
        if *kind == SPACE {
            assert_eq!(*got, SPACE, "the kind of trivia");
            continue;
        }
        let given = consumed.get(significant).unwrap_or(kind);
        assert!(
            got == given || (significant >= sure && got == kind),
            "token {significant}, {text:?}, is {got:?}: consumed as {given:?}"
        );
        significant += 1;
    }
}

/// Whatever a grammar does, the tree holds every byte, each token as it was
/// consumed (as it was lexed, for one that was not), within the depth limit,
/// and the errors are those the calls made up to the first guard that fired,
/// which says so once.
fn grammar(u: &mut Unstructured<'_>) -> Result<()> {
    let fuel = u32::from(u.arbitrary::<u8>()?);
    let max_depth = u32::from(u.arbitrary::<u8>()?);
    let (text, lexemes) = source(u)?;
    let trivia = TokenKind::new(SPACE).map_or(TokenSet::EMPTY, |kind| TokenSet::EMPTY.with(kind));
    let input = Input::new(
        &text,
        lexemes.clone(),
        Grammar {
            eof: EOF,
            error: ERROR,
            trivia,
            max_depth,
        },
    );
    let mut run = Run {
        parser: Parser::with_fuel(&input, fuel),
        model: Model {
            kinds: lexemes
                .iter()
                .map(|lexeme| lexeme.kind)
                .filter(|&kind| kind != SPACE)
                .collect(),
            consumed: Vec::new(),
            fuel: (fuel, fuel),
            stalled: false,
            depth: (0, max_depth),
            silent: false,
            syntax: 0,
            too_deep: 0,
            stalls: 0,
        },
        open: Vec::new(),
        refused: Vec::new(),
        closed: None,
        opened: 0,
        closed_at: None,
        root_closed_at: None,
        abandoned: false,
    };
    for _ in 0..CALLS {
        if u.is_empty() {
            break;
        }
        let call = u.arbitrary()?;
        run.call(call, u)?;
    }
    // The nodes still open are left so: a grammar's bug the toolkit mends.
    // The significant tokens before this one, if consumed, keep the kind they were given.
    let sure = if run.abandoned || !run.open.is_empty() {
        run.closed_at
    } else {
        run.root_closed_at
    }
    .unwrap_or(usize::MAX);
    let Run {
        parser, mut model, ..
    } = run;
    model.note_stall();
    let parse = build(&input, parser.finish());

    let (deepest, tokens) = read(&parse.green);
    held(&tokens, &text, &lexemes, &model.consumed, sure);
    assert!(
        deepest <= MAX_TREE_DEPTH,
        "a tree {deepest} nodes deep, past the limit"
    );
    assert_eq!(parse.depth, deepest, "`Parse::depth`");
    let count = |wanted: fn(ErrorKind) -> bool| {
        parse
            .errors
            .iter()
            .filter(|error| wanted(error.kind))
            .count()
    };
    assert_eq!(
        (
            count(|kind| kind == ErrorKind::Syntax),
            count(|kind| matches!(kind, ErrorKind::TooDeep { .. })),
            count(|kind| kind == ErrorKind::Stalled),
        ),
        (model.syntax, model.too_deep, model.stalls),
        "the errors: the grammar's, the nesting guard's and the fuel guard's"
    );
    assert_eq!(
        parse.errors.len(),
        model.syntax + model.too_deep + model.stalls,
        "an error of a kind no parser records: {:?}",
        parse.errors
    );
    Ok(())
}

/// Lexemes that tile the source are kept as they are; with one missing, the
/// source is one lexeme of the error kind.
fn tiles(u: &mut Unstructured<'_>) -> Result<()> {
    fn parts(lexemes: &[Lexeme]) -> Vec<(SyntaxKind, TextRange)> {
        lexemes.iter().map(|l| (l.kind, l.range)).collect()
    }
    let missing = usize::from(u.arbitrary::<u8>()?);
    let (text, lexemes) = source(u)?;
    assert_eq!(
        parts(&tile(&text, lexemes.clone(), ERROR)),
        parts(&lexemes),
        "lexemes that tile {text:?}"
    );
    if !lexemes.is_empty() {
        let mut holed = lexemes;
        holed.remove(missing % holed.len());
        assert_eq!(
            parts(&tile(&text, holed, ERROR)),
            [(ERROR, TextRange::up_to(TextSize::of(text.as_str())))],
            "lexemes with a hole in {text:?}"
        );
    }
    Ok(())
}

/// Where a string's body closes, or where it fails, as [`Escape`] documents
/// each rule, a byte at a time.
fn body(b: &[u8], from: usize, rule: QuoteRule) -> std::result::Result<usize, usize> {
    let mut i = from;
    while let Some(&c) = b.get(i) {
        let next = b.get(i + 1).copied();
        if c == b'\\' && rule.escape == Escape::Backslash {
            if next.is_none_or(|n| rule.unescaped.contains(n)) {
                return Err(i);
            }
            i += 2;
        } else if rule.stops.contains(c) {
            return Err(i);
        } else if c != rule.delim {
            i += 1;
        } else if rule.escape == Escape::Doubled && next == Some(c) {
            i += 2;
        } else if rule.escape == Escape::Prev && b[..i].ends_with(b"\\") {
            i += 1;
        } else {
            return Ok(i + 1);
        }
    }
    Err(b.len())
}

/// The scan of a quoted body from any byte, the text's first included.
fn quotes(u: &mut Unstructured<'_>) -> Result<()> {
    let from = usize::from(u.arbitrary::<u8>()?);
    let shape = u.arbitrary::<u8>()?;
    let line = |flag: u8| {
        if shape & flag == 0 {
            ByteSet::none()
        } else {
            ByteSet::none().with(b'\n')
        }
    };
    let rule = QuoteRule {
        delim: if shape & 1 == 0 { b'"' } else { b'\'' },
        escape: match u.arbitrary::<u8>()? % 3 {
            0 => Escape::Backslash,
            1 => Escape::Prev,
            _ => Escape::Doubled,
        },
        stops: line(2),
        unescaped: line(4),
    };
    let (text, _) = source(u)?;
    let from = from % (text.len() + 1);
    assert_eq!(
        quoted_body(text.as_bytes(), from, rule),
        body(text.as_bytes(), from, rule),
        "the body of {text:?} from {from} under {rule:?}"
    );
    Ok(())
}
