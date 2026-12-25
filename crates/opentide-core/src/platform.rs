//! The built-in platforms, by name: [`PlatformId`], the one type for a
//! platform a crate of any layer names. What opentide does with each (its
//! label, its capabilities, its languages) is `opentide_schema::platforms`'
//! table, one row per variant.
//!
//! Code that treats platforms differently matches on [`PlatformId`] without a
//! wildcard, so a new platform does not compile until each such place has
//! answered for it (#4704).
//!
//! Proved with Verus (#2613, `.agents/skills/verus/SKILL.md`): every variant
//! is in [`PlatformId::ALL`] at its own position, no two are written for one
//! identifier, and [`PlatformId::parse`] gives a platform exactly for its
//! identifier, so `parse(p.as_str()) == Some(p)`. None of them can panic. A
//! normal build erases the specs and proofs.

use vstd::prelude::*;

/// How many platforms are built in.
#[verus_verify]
pub const COUNT: usize = 15;

/// A built-in platform, by name: what code matches on in place of its
/// identifier's text. Its variants are the rows of
/// `opentide_schema::platforms::PLATFORMS`, in their order. A platform
/// plugin's identifier is none of them ([`PlatformId::parse`] gives `None`).
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PlatformId {
    /// `sentinel`: Microsoft Sentinel.
    Sentinel,
    /// `microsoft_defender`: Microsoft Defender.
    MicrosoftDefender,
    /// `splunk`: Splunk Enterprise Security.
    Splunk,
    /// `sentinel_one`: SentinelOne.
    SentinelOne,
    /// `crowdstrike`: CrowdStrike Falcon.
    Crowdstrike,
    /// `harfanglab`: HarfangLab.
    Harfanglab,
    /// `carbon_black_cloud`: Carbon Black Cloud.
    CarbonBlackCloud,
    /// `elastic`: Elastic Security.
    Elastic,
    /// `sysdig`: Sysdig Secure.
    Sysdig,
    /// `bitdefender`: Bitdefender GravityZone.
    Bitdefender,
    /// `graylog`: Graylog.
    Graylog,
    /// `exabeam`: Exabeam New-Scale SIEM.
    Exabeam,
    /// `google_secops`: Google Security Operations.
    GoogleSecops,
    /// `datadog`: Datadog Cloud SIEM.
    Datadog,
    /// `rapid7`: Rapid7 SIEM.
    Rapid7,
}

#[verus_verify]
impl PlatformId {
    /// Every built-in platform, in the order every list of them takes.
    pub const ALL: [Self; COUNT] = [
        Self::Sentinel,
        Self::MicrosoftDefender,
        Self::Splunk,
        Self::SentinelOne,
        Self::Crowdstrike,
        Self::Harfanglab,
        Self::CarbonBlackCloud,
        Self::Elastic,
        Self::Sysdig,
        Self::Bitdefender,
        Self::Graylog,
        Self::Exabeam,
        Self::GoogleSecops,
        Self::Datadog,
        Self::Rapid7,
    ];

    /// The identifier: the key under a rule's `configurations`, the
    /// configuration's `platforms` and the `--platform` value.
    #[verus_spec(r => ensures r@ == written(self))]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Sentinel => "sentinel",
            Self::MicrosoftDefender => "microsoft_defender",
            Self::Splunk => "splunk",
            Self::SentinelOne => "sentinel_one",
            Self::Crowdstrike => "crowdstrike",
            Self::Harfanglab => "harfanglab",
            Self::CarbonBlackCloud => "carbon_black_cloud",
            Self::Elastic => "elastic",
            Self::Sysdig => "sysdig",
            Self::Bitdefender => "bitdefender",
            Self::Graylog => "graylog",
            Self::Exabeam => "exabeam",
            Self::GoogleSecops => "google_secops",
            Self::Datadog => "datadog",
            Self::Rapid7 => "rapid7",
        }
    }

    /// The built-in platform `id` names; `None` for any other text, a
    /// plugin's identifier included. With [`PlatformId::as_str`]'s contract,
    /// `parse(p.as_str()) == Some(p)` for every platform.
    #[verus_spec(r => ensures forall|p: Self| #[trigger] written(p) == id@ <==> r == Some(p))]
    pub fn parse(id: &str) -> Option<Self> {
        proof! {
            lemma_written_unique();
            lemma_all_in_order();
        }
        let all = Self::ALL;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= COUNT,
                all == Self::ALL,
                forall|j: int| 0 <= j < i ==> written(#[trigger] all[j]) != id@,
            decreases COUNT - i,
        ))]
        while i < COUNT {
            if all[i].as_str() == id {
                return Some(all[i]);
            }
            i += 1;
        }
        proof! {
            assert forall|p: Self| #[trigger] written(p) != id@ by {
                assert(all[index(p)] == p);
            }
        }
        None
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The identifier variant `p` is written for.
pub open spec fn written(p: PlatformId) -> Seq<char> {
    match p {
        PlatformId::Sentinel => "sentinel"@,
        PlatformId::MicrosoftDefender => "microsoft_defender"@,
        PlatformId::Splunk => "splunk"@,
        PlatformId::SentinelOne => "sentinel_one"@,
        PlatformId::Crowdstrike => "crowdstrike"@,
        PlatformId::Harfanglab => "harfanglab"@,
        PlatformId::CarbonBlackCloud => "carbon_black_cloud"@,
        PlatformId::Elastic => "elastic"@,
        PlatformId::Sysdig => "sysdig"@,
        PlatformId::Bitdefender => "bitdefender"@,
        PlatformId::Graylog => "graylog"@,
        PlatformId::Exabeam => "exabeam"@,
        PlatformId::GoogleSecops => "google_secops"@,
        PlatformId::Datadog => "datadog"@,
        PlatformId::Rapid7 => "rapid7"@,
    }
}

/// The variant's position.
pub open spec fn index(p: PlatformId) -> int {
    p as int
}

/// No two variants are written for one identifier.
pub proof fn lemma_written_unique()
    ensures
        forall|a: PlatformId, b: PlatformId| #[trigger]
            written(a) == #[trigger] written(b) ==> a == b,
{
    reveal_strlit("sentinel");
    reveal_strlit("microsoft_defender");
    reveal_strlit("splunk");
    reveal_strlit("sentinel_one");
    reveal_strlit("crowdstrike");
    reveal_strlit("harfanglab");
    reveal_strlit("carbon_black_cloud");
    reveal_strlit("elastic");
    reveal_strlit("sysdig");
    reveal_strlit("bitdefender");
    reveal_strlit("graylog");
    reveal_strlit("exabeam");
    reveal_strlit("google_secops");
    reveal_strlit("datadog");
    reveal_strlit("rapid7");
}

/// [`PlatformId::ALL`] holds the variants in their order: entry `i` is the
/// variant at position `i`, and every variant is at its own position.
pub proof fn lemma_all_in_order()
    ensures
        forall|i: int| 0 <= i < COUNT ==> index(#[trigger] PlatformId::ALL[i]) == i,
        forall|p: PlatformId| 0 <= #[trigger] index(p) < COUNT && PlatformId::ALL[index(p)] == p,
{
}

} // verus!

/// Every identifier, in [`PlatformId::ALL`]'s order.
pub const IDS: [&str; COUNT] = {
    let mut out = [""; COUNT];
    let mut index = 0;
    while index < COUNT {
        out[index] = PlatformId::ALL[index].as_str();
        index += 1;
    }
    out
};

impl std::fmt::Display for PlatformId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Text that names no built-in platform: a plugin's identifier, a typo, or
/// an identifier in another case (`Sentinel`). It carries the text as given.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{0:?} is not a built-in platform")]
pub struct UnknownPlatform(pub String);

impl std::str::FromStr for PlatformId {
    type Err = UnknownPlatform;

    /// [`PlatformId::parse`], with the text kept in the error.
    fn from_str(id: &str) -> Result<Self, Self::Err> {
        Self::parse(id).ok_or_else(|| UnknownPlatform(id.to_owned()))
    }
}

/// Written as its identifier (`"sentinel_one"`), as `configurations` and
/// `platforms` hold it.
impl serde::Serialize for PlatformId {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

/// Read from its identifier, exactly: any other text, a plugin's included,
/// is an `unknown variant` error listing the built-in identifiers.
impl<'de> serde::Deserialize<'de> for PlatformId {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;

        impl serde::de::Visitor<'_> for Visitor {
            type Value = PlatformId;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a built-in platform identifier")
            }

            fn visit_str<E: serde::de::Error>(self, id: &str) -> Result<PlatformId, E> {
                PlatformId::parse(id).ok_or_else(|| E::unknown_variant(id, &IDS))
            }
        }

        deserializer.deserialize_str(Visitor)
    }
}

#[cfg(test)]
mod tests {
    use super::{COUNT, IDS, PlatformId, UnknownPlatform};

    /// Each variant is one identifier, which only it parses from.
    #[test]
    fn platform_ids_parse_from_their_identifier_alone() {
        for (platform, id) in PlatformId::ALL.into_iter().zip(IDS) {
            assert_eq!(platform.as_str(), id);
            assert_eq!(PlatformId::parse(id), Some(platform));
        }
        let distinct: std::collections::BTreeSet<_> = IDS.into_iter().collect();
        assert_eq!(distinct.len(), COUNT);
        assert_eq!(PlatformId::parse("my_plugin"), None);
    }

    /// `FromStr`, `Display` and serde round-trip every identifier exactly;
    /// anything else (a plugin's id, another case, padding, non-ASCII text)
    /// is refused, its text kept in the error.
    #[test]
    fn platform_ids_round_trip_through_text_and_serde() {
        for platform in PlatformId::ALL {
            let text = platform.to_string();
            assert_eq!(text.parse::<PlatformId>(), Ok(platform));
            let json = serde_json::to_string(&platform).unwrap();
            assert_eq!(json, format!("\"{text}\""));
            assert_eq!(serde_json::from_str::<PlatformId>(&json).unwrap(), platform);
        }
        assert_eq!(
            serde_json::from_str::<PlatformId>("3")
                .unwrap_err()
                .to_string(),
            "invalid type: integer `3`, expected a built-in platform identifier at line 1 column 1"
        );
        for unknown in [
            "",
            "my_plugin",
            "Sentinel",
            "SENTINEL",
            " sentinel",
            "sentinel ",
            "sentinel-one",
            "sentinél",
            "😀",
            "sentinel\u{0}",
        ] {
            assert_eq!(
                unknown.parse::<PlatformId>(),
                Err(UnknownPlatform(unknown.to_owned()))
            );
            let json = serde_json::to_string(unknown).unwrap();
            let error = serde_json::from_str::<PlatformId>(&json).unwrap_err();
            assert!(error.to_string().contains("unknown variant"), "{error}");
        }
        assert_eq!(
            "sentinél".parse::<PlatformId>().unwrap_err().to_string(),
            "\"sentinél\" is not a built-in platform"
        );
        assert!(serde_json::from_str::<PlatformId>("1").is_err());
    }
}
