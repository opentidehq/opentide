//! The runtime of the typed AST `cargo xtask codegen` generates from a
//! language's `.ungram`: the [`AstNode`] trait its wrappers implement and the
//! [`support`] functions their accessors call, generic over a [`Language`].
//!
//! A wrapper is a view of a [`SyntaxNode`] of one kind (or, for an enum, of
//! one of several): it owns nothing the tree does not, and `cast` never
//! fails on a tree that conforms to the grammar ([`crate::conformance`]).

use std::marker::PhantomData;

use rowan::{Language, SyntaxNode, SyntaxToken};

/// A typed view of a syntax node: a struct for one node kind, an enum for a
/// choice between kinds.
pub trait AstNode: Sized {
    /// The language whose trees this node views.
    type Language: Language;

    /// Whether a node of `kind` is one of this type.
    fn can_cast(kind: <Self::Language as Language>::Kind) -> bool;

    /// The typed view of `syntax`, or `None` when it is not one of this type.
    fn cast(syntax: SyntaxNode<Self::Language>) -> Option<Self>;

    /// The node viewed.
    fn syntax(&self) -> &SyntaxNode<Self::Language>;
}

/// The children of a node that are of one [`AstNode`] type, in source order.
///
/// Walks the siblings one at a time: rowan's `children()` makes the next
/// sibling's node before it hands out the one before it (a node is an
/// allocation), so a read that stops at the first match made one node more
/// than it looked at. Every accessor of the generated wrappers stops early.
#[derive(Debug, Clone)]
pub struct AstChildren<N: AstNode> {
    parent: SyntaxNode<N::Language>,
    /// The last child looked at; `None` before the first and after the last.
    last: Option<SyntaxNode<N::Language>>,
    started: bool,
    ty: PhantomData<fn() -> N>,
}

impl<N: AstNode> AstChildren<N> {
    fn new(parent: &SyntaxNode<N::Language>) -> Self {
        Self {
            parent: parent.clone(),
            last: None,
            started: false,
            ty: PhantomData,
        }
    }
}

impl<N: AstNode> Iterator for AstChildren<N> {
    type Item = N;

    fn next(&mut self) -> Option<N> {
        loop {
            let node = if self.started {
                self.last.as_ref()?.next_sibling()
            } else {
                self.started = true;
                self.parent.first_child()
            };
            self.last.clone_from(&node);
            if let Some(typed) = N::cast(node?) {
                return Some(typed);
            }
        }
    }
}

/// The child accessors of generated wrappers.
pub mod support {
    use std::ops::Range;

    use rowan::TextSize;

    use super::{AstChildren, AstNode, Language, SyntaxNode, SyntaxToken};

    /// The first child of `parent` that is an `N`.
    pub fn child<N: AstNode>(parent: &SyntaxNode<N::Language>) -> Option<N> {
        nth_child(parent, 0)
    }

    /// The `n`th (from 0) child of `parent` that is an `N`.
    pub fn nth_child<N: AstNode>(parent: &SyntaxNode<N::Language>, n: usize) -> Option<N> {
        AstChildren::new(parent).nth(n)
    }

    /// Every child of `parent` that is an `N`.
    pub fn children<N: AstNode>(parent: &SyntaxNode<N::Language>) -> AstChildren<N> {
        AstChildren::new(parent)
    }

    /// The first token directly under `parent` whose kind is `kind`.
    pub fn token<L: Language>(parent: &SyntaxNode<L>, kind: L::Kind) -> Option<SyntaxToken<L>> {
        token_in(parent, &[kind])
    }

    /// Every token directly under `parent` whose kind is one of `kinds`, in
    /// order: a choice of tokens under `*` (`(op:('+' | '-') Expr)*`).
    pub fn tokens_in<L: Language>(
        parent: &SyntaxNode<L>,
        kinds: &[L::Kind],
    ) -> Vec<SyntaxToken<L>> {
        parent
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .filter(|token| kinds.contains(&token.kind()))
            .collect()
    }

    /// Where a node starts, as a bound of [`tokens_between`].
    pub const START: TextSize = TextSize::new(0);

    /// Where a node ends, as a bound of [`tokens_between`].
    pub const END: TextSize = TextSize::new(u32::MAX);

    /// Where the tokens after `mark` start; without a `mark`, none do.
    pub fn after<L: Language>(mark: Option<SyntaxToken<L>>) -> TextSize {
        mark.map_or(END, |token| token.text_range().end())
    }

    /// Where the tokens after `mark` start; without a `mark`, all do.
    pub fn after_any<L: Language>(mark: Option<SyntaxToken<L>>) -> TextSize {
        mark.map_or(START, |token| token.text_range().end())
    }

    /// Where the tokens before `mark` end; without a `mark`, none do.
    pub fn before<L: Language>(mark: Option<SyntaxToken<L>>) -> TextSize {
        mark.map_or(START, |token| token.text_range().start())
    }

    /// [`tokens_in`], of the tokens that stand in `bounds`: for a rule in
    /// which another child may be a token of the same kind.
    pub fn tokens_between<L: Language>(
        parent: &SyntaxNode<L>,
        bounds: Range<TextSize>,
        kinds: &[L::Kind],
    ) -> Vec<SyntaxToken<L>> {
        let mut tokens = tokens_in(parent, kinds);
        tokens.retain(|token| {
            let at = token.text_range();
            bounds.start <= at.start() && at.end() <= bounds.end
        });
        tokens
    }

    /// The first of [`tokens_between`].
    pub fn token_between<L: Language>(
        parent: &SyntaxNode<L>,
        bounds: Range<TextSize>,
        kinds: &[L::Kind],
    ) -> Option<SyntaxToken<L>> {
        tokens_between(parent, bounds, kinds).into_iter().next()
    }

    /// The first token directly under `parent` whose kind is one of `kinds`.
    pub fn token_in<L: Language>(
        parent: &SyntaxNode<L>,
        kinds: &[L::Kind],
    ) -> Option<SyntaxToken<L>> {
        // Element by element: `children_with_tokens()` makes the next
        // element before it hands out this one (see [`AstChildren`]).
        let mut at = parent.first_child_or_token();
        while let Some(element) = at {
            if let rowan::NodeOrToken::Token(token) = &element
                && kinds.contains(&token.kind())
            {
                return Some(token.clone());
            }
            at = element.next_sibling_or_token();
        }
        None
    }
}
