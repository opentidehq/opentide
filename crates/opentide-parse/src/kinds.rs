//! The glue between a language's kinds and rowan, which every language writes the same way:
//! [`kinds!`](crate::kinds) declares the enum of kinds and the list of them,
//! [`kind_plumbing!`](crate::kind_plumbing) the conversions and the rowan language.
//!
//! Proved in part (docs/internal/proofs.md): `raw`; `from_raw` and `set` have contracts a grammar's
//! proof trusts. The rest is out of Verus's scope (rule 4): rowan kinds and language glue

/// Declares a language's enum of kinds, and the list of its kinds in declaration order that
/// [`kind_plumbing!`](crate::kind_plumbing) turns a raw kind back into a variant with. The enum
/// is `repr(u16)`, so a kind's place in the list is its raw kind.
///
/// Declare the token kinds first (below [`TokenSet::CAPACITY`](crate::TokenSet::CAPACITY)), then
/// the node kinds.
///
/// See [`kind_plumbing!`](crate::kind_plumbing) for an example.
#[macro_export]
macro_rules! kinds {
    (
        $(#[$meta:meta])*
        $vis:vis enum $Kind:ident {
            $($(#[$kind_meta:meta])* $kind:ident),* $(,)?
        }

        $(#[$all_meta:meta])*
        $all_vis:vis const $ALL:ident;
    ) => {
        $(#[$meta])*
        #[$crate::vstd::prelude::verus_verify]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(u16)]
        $vis enum $Kind {
            $($(#[$kind_meta])* $kind,)*
        }

        $(#[$all_meta])*
        $all_vis const $ALL: &[$Kind] = &[$($Kind::$kind),*];
    };
}

/// Ties a language's enum of kinds to rowan: `raw`, `from_raw` and `set` on the enum, and the
/// language itself, an empty enum that implements [`rowan::Language`].
///
/// It takes the list of every kind in declaration order (`all`: [`kinds!`](crate::kinds) writes
/// it), the first node kind, which no token set can hold, and the kind that stands for a raw
/// kind that is none of the language's. The visibility before `impl` is that of the functions.
///
/// ```
/// opentide_parse::kinds! {
///     /// A token or node kind of a toy language.
///     pub enum SyntaxKind {
///         // Tokens.
///         Word,
///         Plus,
///         // Nodes.
///         Sum,
///         Error,
///     }
///
///     /// Every kind, in declaration order.
///     const ALL;
/// }
///
/// opentide_parse::kind_plumbing! {
///     pub impl SyntaxKind { all: ALL, first_node: Sum, error: Error }
///
///     /// The rowan language of the toy language.
///     pub enum Toy {}
/// }
///
/// pub type SyntaxNode = rowan::SyntaxNode<Toy>;
///
/// const OPERATORS: opentide_parse::TokenSet = SyntaxKind::set(&[SyntaxKind::Plus]);
/// assert!(OPERATORS.contains(SyntaxKind::Plus.raw()));
/// assert_eq!(SyntaxKind::from_raw(SyntaxKind::Sum.raw()), SyntaxKind::Sum);
/// assert_eq!(SyntaxKind::from_raw(rowan::SyntaxKind(9)), SyntaxKind::Error);
/// ```
///
/// A node kind in a constant set fails the build:
///
/// ```compile_fail,E0080
/// # opentide_parse::kinds! { pub enum SyntaxKind { Word, Sum, Error } const ALL; }
/// # opentide_parse::kind_plumbing! {
/// #     pub impl SyntaxKind { all: ALL, first_node: Sum, error: Error }
/// #     pub enum Toy {}
/// # }
/// const SET: opentide_parse::TokenSet = SyntaxKind::set(&[SyntaxKind::Sum]);
/// ```
#[macro_export]
macro_rules! kind_plumbing {
    (
        $fn_vis:vis impl $Kind:ident {
            all: $ALL:ident, first_node: $first_node:ident, error: $error:ident $(,)?
        }

        $(#[$meta:meta])*
        $vis:vis enum $Lang:ident {}
    ) => {
        const _: () = {
            use $crate::vstd::prelude::*;

            verus! {

            impl $Kind {
                /// Whether `raw` is the number of no kind of the language.
                $fn_vis open spec fn foreign(raw: u16) -> bool {
                    forall|k: Self| #[trigger] k.code() != raw
                }

                /// The number of the kind: its place in the list.
                $fn_vis open spec fn code(self) -> u16 {
                    self as u16
                }
            }

            // The two `const fn`s are here and not under `#[verus_spec]`: rustdoc evaluates the
            // token sets that call them, and `cargo xtask verusdoc` can cut a contract out of a
            // source file, not out of what a macro writes.
            impl $Kind {
                /// The raw rowan kind.
                #[must_use]
                $fn_vis const fn raw(self) -> (r: $crate::rowan::SyntaxKind)
                    ensures
                        r.0 == self.code(),
                {
                    $crate::rowan::SyntaxKind(self as u16)
                }

                /// A set of token kinds.
                ///
                /// Call it in a `const` (an item or a `const { }` block): a node kind
                /// there fails the build instead of a run.
                #[must_use]
                #[verifier::external_body]
                $fn_vis const fn set(kinds: &[Self]) -> (r: $crate::TokenSet)
                    ensures
                        forall|k: u16| #[trigger] r@.contains(k)
                            == (exists|i: int| 0 <= i < kinds@.len() && (#[trigger] kinds@[i]).code() == k),
                {
                    let mut set = $crate::TokenSet::EMPTY;
                    let mut i = 0;
                    while i < kinds.len() {
                        assert!(
                            (kinds[i] as u16) < Self::$first_node as u16,
                            "a node kind in a token set"
                        );
                        let Some(kind) = $crate::TokenKind::new(kinds[i].raw()) else {
                            panic!("a token kind past TokenSet::CAPACITY");
                        };
                        set = set.with(kind);
                        i += 1;
                    }
                    set
                }
            }

            } // verus!

            #[verus_verify]
            impl $Kind {
                /// The kind of a raw rowan kind (the error kind for one that is none of ours).
                #[must_use]
                #[verus_verify(external_body)]
                #[verus_spec(r =>
                    ensures
                        r.code() == raw.0 || r == Self::$error && Self::foreign(raw.0),
                )]
                $fn_vis fn from_raw(raw: $crate::rowan::SyntaxKind) -> Self {
                    $ALL.get(usize::from(raw.0)).copied().unwrap_or(Self::$error)
                }
            }
        };

        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        $vis enum $Lang {}

        impl $crate::rowan::Language for $Lang {
            type Kind = $Kind;
            fn kind_from_raw(raw: $crate::rowan::SyntaxKind) -> $Kind {
                $Kind::from_raw(raw)
            }
            fn kind_to_raw(kind: $Kind) -> $crate::rowan::SyntaxKind {
                kind.raw()
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use crate as opentide_parse;
    use rowan::Language as _;

    opentide_parse::kinds! {
        /// Two tokens and two nodes.
        pub(super) enum Kind {
            Word,
            /// The last token.
            Plus,
            Sum,
            Error,
        }

        /// Every kind.
        const ALL;
    }

    opentide_parse::kind_plumbing! {
        pub(super) impl Kind { all: ALL, first_node: Sum, error: Error }

        /// The language of them.
        pub(super) enum Toy {}
    }

    #[test]
    fn a_kind_is_its_place_in_the_list_and_comes_back_from_it() {
        assert_eq!(ALL, [Kind::Word, Kind::Plus, Kind::Sum, Kind::Error]);
        for (i, &kind) in (0u16..).zip(ALL) {
            assert_eq!(kind.raw(), rowan::SyntaxKind(i));
            assert_eq!(Kind::from_raw(kind.raw()), kind);
            assert_eq!(Toy::kind_to_raw(kind), kind.raw());
            assert_eq!(Toy::kind_from_raw(kind.raw()), kind);
        }
    }

    #[test]
    fn a_raw_kind_that_is_none_of_the_languages_is_the_error_kind() {
        for raw in [4, u16::MAX].map(rowan::SyntaxKind) {
            assert_eq!(Kind::from_raw(raw), Kind::Error);
            assert_eq!(Toy::kind_from_raw(raw), Kind::Error);
        }
    }

    #[test]
    fn a_set_holds_the_tokens_it_is_given_and_no_other() {
        const BOTH: opentide_parse::TokenSet = Kind::set(&[Kind::Word, Kind::Plus]);
        const ONE: opentide_parse::TokenSet = Kind::set(&[Kind::Plus]);
        assert_eq!(BOTH.len(), 2);
        assert!(!ONE.contains(Kind::Word.raw()) && ONE.contains(Kind::Plus.raw()));
        assert!(Kind::set(&[]).is_empty());
    }

    #[test]
    #[should_panic(expected = "a node kind in a token set")]
    fn a_set_refuses_a_node_kind() {
        let _ = Kind::set(&[Kind::Word, Kind::Sum]);
    }
}
