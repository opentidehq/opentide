//! `math.round`, whose half is open.
//!
//! Verus: pending #5246

/// How a half is rounded.
#[derive(Clone, Copy)]
pub(super) enum Half {
    Away,
    Even,
}

impl crate::form::Value for Half {
    fn json(self) -> crate::form::Json {
        crate::form::text(match self {
            Self::Away => "away",
            Self::Even => "even",
        })
    }
}
