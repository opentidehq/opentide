//! Which texts are durations, times, addresses and networks. The proofs say
//! that the functions agree with the formal definition; the cases here, those
//! of the specification's fixtures among them, are what the definition is
//! compared with.
//!
//! Verus: out of scope (rule 1): tests

use std::net::{Ipv4Addr, Ipv6Addr};

use opentide_mir::{Network, duration, network, time};
use proptest::prelude::*;

const SECOND: i64 = 1_000_000_000;

#[test]
fn durations() {
    let cases = [
        ("15m", Some(900 * SECOND)),
        ("1h30m", Some(5400 * SECOND)),
        ("7d", Some(604_800 * SECOND)),
        ("1w", Some(604_800 * SECOND)),
        ("-1s500ms", Some(-1_500_000_000)),
        ("2us3ns", Some(2003)),
        ("0s", Some(0)),
        ("1m1m", Some(120 * SECOND)),
        ("00000000000000000000000000000001s", Some(SECOND)),
        ("9223372036854775807ns", Some(i64::MAX)),
        ("-9223372036854775808ns", Some(i64::MIN)),
        ("9223372036854775808ns", None),
        ("99999999999999999999999999999999999999999999999999w", None),
        ("", None),
        ("-", None),
        ("+1s", None),
        ("1", None),
        ("s", None),
        ("1.5s", None),
        ("1S", None),
        ("1min", None),
        ("1s ", None),
    ];
    for (text, expected) in cases {
        assert_eq!(duration(text), expected, "{text:?}");
    }
}

#[test]
fn times() {
    let cases = [
        ("1970-01-01T00:00:00Z", Some(0)),
        ("1969-12-31T23:59:59.999999999Z", Some(-1)),
        ("2026-01-01t10:00:00z", Some(1_767_261_600 * SECOND)),
        (
            "2026-01-01 10:00:00.120+02:30",
            Some(1_767_252_600 * SECOND + 120_000_000),
        ),
        ("2024-02-29T00:00:00-00:00", Some(1_709_164_800 * SECOND)),
        ("2262-04-11T23:47:16.854775807Z", Some(i64::MAX)),
        ("2262-04-11T23:47:16.854775808Z", None),
        ("1677-09-21T00:12:43.145224192Z", Some(i64::MIN)),
        ("0000-01-01T00:00:00Z", None),
        ("2100-02-29T00:00:00Z", None),
        ("2026-02-29T00:00:00Z", None),
        ("2026-04-31T00:00:00Z", None),
        ("2026-13-01T00:00:00Z", None),
        ("2026-00-01T00:00:00Z", None),
        ("2026-01-00T00:00:00Z", None),
        ("2026-01-01T10:00:00.1234567891Z", None),
        ("2016-12-31T23:59:60Z", None),
        ("2026-01-01T24:00:00Z", None),
        ("2026-01-01T10:00:00+24:00", None),
        ("2026-01-01T10:00:00+0100", None),
        ("2026-01-01T10:00:00", None),
        ("2026-01-01T10:00Z", None),
        ("2026-01-01T10:00:00.Z", None),
        (" 2026-01-01T10:00:00Z", None),
        ("", None),
    ];
    for (text, expected) in cases {
        assert_eq!(time(text), expected, "{text:?}");
    }
}

/// The parts of a network, to compare.
fn parts(n: Network) -> (bool, u128, Option<u8>) {
    (n.six, n.number, n.prefix)
}

#[test]
fn networks() {
    let cases = [
        ("10.0.0.0/8", Some((false, 0x0a00_0000, Some(8)))),
        ("10.9.9.9/0", Some((false, 0x0a09_0909, Some(0)))),
        ("10.0.0.1/32", Some((false, 0x0a00_0001, Some(32)))),
        ("10.0.0.1/33", None),
        ("10.0.0.1/08", None),
        ("10.0.0.1/", None),
        ("10.0.0.1/8/8", None),
        ("10.0.0.0/255.0.0.0", None),
        ("/8", None),
        ("::/0", Some((true, 0, Some(0)))),
        ("::1/128", Some((true, 1, Some(128)))),
        ("::1/129", None),
        ("::1/1000", None),
    ];
    for (text, expected) in cases {
        assert_eq!(network(text).map(parts), expected, "{text:?}");
    }
}

/// What the standard library reads as an address.
fn standard(text: &str) -> Option<(bool, u128, Option<u8>)> {
    if let Ok(v4) = text.parse::<Ipv4Addr>() {
        return Some((false, u128::from(u32::from(v4)), None));
    }
    let v6 = text.parse::<Ipv6Addr>().ok()?;
    Some((true, u128::from(v6), None))
}

#[test]
fn addresses_the_standard_library_reads_alike() {
    for text in [
        "10.0.0.1",
        "10.0.0.01",
        "10.0.1",
        "10.0.0.256",
        "0:0::1",
        "2001:DB8:0:0:1:0:0:1",
        "1:2:3:4:5:6:7::",
        "::1:2:3:4:5:6:7",
        "1:2:3:4:5:6:7::8",
        "1::2::3",
        ":::",
        "::ffff:10.0.0.1",
        "1:2:3:4:5:6:10.0.0.1",
        "1:2:3:4:5:6:7:10.0.0.1",
        "1:2:3:4:5:10.0.0.1",
        "10.0.0.1::",
        "::10.0.0.1:1",
        "fe80::1%eth0",
        "00001::",
        "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff",
        "1:2:3:4:5:6:7:8:9",
        "::",
        ":",
        "",
    ] {
        assert_eq!(network(text).map(parts), standard(text), "{text:?}");
    }
}

proptest! {
    #[test]
    fn any_address_reads_as_the_standard_library_reads_it(text in "([0-9a-f]{0,5}[:.]{1,2}){0,9}[0-9a-f]{0,5}") {
        prop_assert_eq!(network(&text).map(parts), standard(&text));
    }

    #[test]
    fn written_addresses_read_back(four: u32, six: u128) {
        let (v4, v6) = (Ipv4Addr::from(four), Ipv6Addr::from(six));
        prop_assert_eq!(network(&v4.to_string()).map(parts), Some((false, u128::from(four), None)));
        prop_assert_eq!(network(&v6.to_string()).map(parts), Some((true, six, None)));
    }
}
