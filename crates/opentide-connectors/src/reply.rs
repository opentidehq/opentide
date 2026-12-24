//! What a client reads of an API's answer, typed (#1951): the structs a
//! platform's `Deserialize` types are built from, in place of `.get("key")`
//! chains over [`Json`].
//!
//! A client has always read an answer as tolerantly as `Json::get` does: a
//! member that is missing, or is not the type the client reads, is a member
//! that is not there, and an answer that is JSON of any shape is an answer.
//! The helpers here keep that, so a platform's types decode the same answers
//! the chains did:
//!
//! - [`Answer::read`](crate::answer::Answer::read) reads a body as one
//!   object type, and as that type's default when the body is JSON of
//!   another shape;
//! - [`lenient`], [`object`] and [`object_or_none`] are the `deserialize_with`
//!   of a member whose wrong type is a member that is not there;
//! - [`Member`] keeps a member as the JSON it holds, with `null` apart from
//!   absent, where the client prints or compares it as it came.
//!
//! A member read through them is buffered whole before it is read as its
//! type, as an untagged enum is: its cost is the member's size, which the
//! answer already holds in memory.

use std::fmt;
use std::marker::PhantomData;

use opentide_compile::json::Json;
use serde::Deserialize;
use serde::de::value::MapAccessDeserializer;
use serde::de::{DeserializeOwned, Deserializer, IgnoredAny, MapAccess, Visitor};

/// A value read as `T`, or ignored when it is not one.
#[derive(Deserialize)]
#[serde(untagged)]
pub(crate) enum Reading<T> {
    /// It is a `T`.
    Read(T),
    /// It is anything else.
    Other(IgnoredAny),
}

impl<T: Default> Reading<T> {
    /// The `T` read, or `T::default()`.
    pub(crate) fn or_default(self) -> T {
        match self {
            Self::Read(value) => value,
            Self::Other(_) => T::default(),
        }
    }
}

/// `T` read from a JSON object, and from nothing else: a struct's own
/// `Deserialize` also takes a list, member by member.
#[derive(Debug, Clone, Default)]
pub(crate) struct Obj<T>(pub(crate) T);

impl<'de, T: DeserializeOwned> Deserialize<'de> for Obj<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Members<T>(PhantomData<T>);

        impl<'de, T: DeserializeOwned> Visitor<'de> for Members<T> {
            type Value = T;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object")
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<T, A::Error> {
                T::deserialize(MapAccessDeserializer::new(map))
            }
        }

        deserializer.deserialize_map(Members(PhantomData)).map(Self)
    }
}

/// A `T`, or `T::default()` where the value is not one: the element of a
/// list whose odd members the client ignores.
#[derive(Debug, Clone, Default)]
pub(crate) struct Lenient<T>(pub(crate) T);

impl<'de, T: DeserializeOwned + Default> Deserialize<'de> for Lenient<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        lenient(deserializer).map(Self)
    }
}

/// `deserialize_with` of a member read as `T`, or as `T::default()` when it
/// is anything else.
pub(crate) fn lenient<'de, D, T>(deserializer: D) -> Result<T, D::Error>
where
    D: Deserializer<'de>,
    T: DeserializeOwned + Default,
{
    Reading::<T>::deserialize(deserializer).map(Reading::or_default)
}

/// `deserialize_with` of a member read as the object type `T`, or as
/// `T::default()` when it is not an object.
pub(crate) fn object<'de, D, T>(deserializer: D) -> Result<T, D::Error>
where
    D: Deserializer<'de>,
    T: DeserializeOwned + Default,
{
    Reading::<Obj<T>>::deserialize(deserializer).map(|read| read.or_default().0)
}

/// `deserialize_with` of a member read as the object type `T`, or as `None`
/// when it is not an object (`null` included).
pub(crate) fn object_or_none<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: Deserializer<'de>,
    T: DeserializeOwned,
{
    Ok(
        match Reading::<Option<Obj<T>>>::deserialize(deserializer)? {
            Reading::Read(Some(Obj(value))) => Some(value),
            Reading::Read(None) | Reading::Other(_) => None,
        },
    )
}

/// A member that is there but isn't the type the client reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct OtherType;

/// The text *member* holds: none when it is absent or `null`. For a member
/// that decides whether a rule is deploy's own, where another type must fail
/// the read: taken as absent, it would have the rule created twice (#4825).
pub(crate) fn text_or_none(member: Option<&Json>) -> Result<Option<&str>, OtherType> {
    match member {
        None | Some(Json::Null) => Ok(None),
        Some(Json::Str(text)) => Ok(Some(text)),
        Some(_) => Err(OtherType),
    }
}

/// A page of a vendor's list of rules: the objects *items* holds, and the
/// address of the next page, none when *next* is absent, `null` or empty.
/// `None` when *items* is no list of objects or *next* is anything else: a
/// page read as empty, or as the last one, would leave rules out in silence
/// (#4803).
pub(crate) fn listed_page(
    items: Option<&Json>,
    next: Option<&Json>,
) -> Option<(Vec<Json>, Option<String>)> {
    let items = items?.as_array()?;
    let next = text_or_none(next).ok()?.filter(|next| !next.is_empty());
    items
        .iter()
        .all(|item| item.as_object().is_some())
        .then(|| (items.clone(), next.map(str::to_owned)))
}

/// Whether *flag* says there is more than the answer holds: anything but
/// `false`, `null` or absent does, since a flag that can't be read is no proof
/// that the answer is whole (#4803).
pub(crate) fn says_more(flag: Option<&Json>) -> bool {
    !matches!(flag, None | Some(Json::Null | Json::Bool(false)))
}

/// A member, read as the `T` it holds (the JSON it is, by default). `null` is
/// a value, as it is to `Json::get`; a member that is missing is
/// [`Member::Absent`].
#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) enum Member<T = Json> {
    /// The object has no such member.
    #[default]
    Absent,
    /// The member, `null` included.
    Present(T),
}

impl<T> Member<T> {
    /// What `Json::get` gives for the member.
    pub(crate) fn get(&self) -> Option<&T> {
        match self {
            Self::Absent => None,
            Self::Present(value) => Some(value),
        }
    }
}

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Member<T> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        T::deserialize(deserializer).map(Self::Present)
    }
}

/// Reads `body` as the object type `T`; `T::default()` for JSON of another
/// shape, and `None` when it is not JSON.
///
/// "Is JSON" and "a key given twice" are [`Json`]'s, exactly as
/// [`Answer::json`](crate::answer::Answer::json) has them: a body it refuses
/// (a lone surrogate, a number out of range, nesting past serde_json's
/// depth) is not JSON here either, never an empty answer (#1142), and the
/// last of a repeated key wins, where a derived struct would fail on a
/// duplicate. The typed read is then of that value, straight from the
/// parsed [`Json`] (`&Json` is a serde `Deserializer`), as a read of the
/// value's own text would give it: a member the type refuses is the whole
/// answer's default.
///
/// A number is what [`Json`] holds: a whole number above `u64::MAX` is a
/// float, so an `i128` or `u128` field given one is refused, as is an
/// `i64` or `u64` field (the answer is then `T::default()`).
pub(crate) fn read<T>(body: &[u8]) -> Option<T>
where
    T: DeserializeOwned + Default,
{
    let json: Json = serde_json::from_slice(body).ok()?;
    Some(read_json(&json))
}

/// `json` read as the object type `T`; `T::default()` for a value of another
/// shape or a member `T` refuses.
pub(crate) fn read_json<T>(json: &Json) -> T
where
    T: DeserializeOwned + Default,
{
    if !matches!(json, Json::Object(_)) {
        return T::default();
    }
    Obj::<T>::deserialize(json)
        .map(|Obj(value)| value)
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Default, PartialEq, Deserialize)]
    struct Page {
        #[serde(default, deserialize_with = "lenient")]
        value: Vec<i64>,
        #[serde(default, deserialize_with = "object")]
        inner: Inner,
        #[serde(default, deserialize_with = "object_or_none")]
        maybe: Option<Inner>,
        #[serde(default)]
        raw: Member,
    }

    #[derive(Debug, Default, PartialEq, Deserialize)]
    struct Inner {
        #[serde(default)]
        name: Option<String>,
    }

    fn page(text: &str) -> Option<Page> {
        read(text.as_bytes())
    }

    #[test]
    fn a_member_of_another_type_is_not_there() {
        assert_eq!(
            page(r#"{"value":[1,2],"inner":{"name":"n"},"maybe":{},"raw":null}"#),
            Some(Page {
                value: vec![1, 2],
                inner: Inner {
                    name: Some("n".into())
                },
                maybe: Some(Inner { name: None }),
                raw: Member::Present(Json::Null),
            })
        );
        assert_eq!(
            page(r#"{"value":"x","inner":[1],"maybe":"x"}"#),
            Some(Page::default())
        );
        assert_eq!(
            page(r#"{"value":[1,"x"],"inner":{"name":5},"maybe":null}"#),
            Some(Page::default())
        );
    }

    #[test]
    fn only_a_false_flag_says_the_answer_is_whole() {
        let more = |text: &str| says_more(Some(&serde_json::from_str(text).unwrap()));
        assert!(!says_more(None));
        assert!(!more("null"));
        assert!(!more("false"));
        for odd in ["true", r#""true""#, r#""false""#, "0", "1", "[]", "{}"] {
            assert!(more(odd), "{odd}");
        }
    }

    #[test]
    fn a_text_member_of_another_type_is_never_none() {
        let read = |text: &str| {
            let json: Json = serde_json::from_str(text).unwrap();
            text_or_none(json.get("m")).map(|held| held.map(str::to_owned))
        };
        assert_eq!(read("{}"), Ok(None));
        assert_eq!(read(r#"{"m":null}"#), Ok(None));
        assert_eq!(read(r#"{"m":""}"#), Ok(Some(String::new())));
        assert_eq!(read(r#"{"m":"x"}"#), Ok(Some("x".to_owned())));
        for other in ["7", "1.5", "false", "[]", r#"["x"]"#, "{}"] {
            assert_eq!(
                read(&format!(r#"{{"m":{other}}}"#)),
                Err(OtherType),
                "{other}"
            );
        }
    }

    #[test]
    fn json_of_another_shape_is_the_default_and_text_is_none() {
        for body in ["[1]", "null", "7", r#""x""#, "{}"] {
            assert_eq!(page(body), Some(Page::default()), "{body}");
        }
        assert_eq!(page("<html>"), None);
        assert_eq!(page(""), None);
        assert_eq!(page(r#"{"a":1} x"#), None);
    }

    /// A member read through an untagged enum's buffer is the JSON a direct
    /// read gives: every kind of number, escapes, and the order of keys.
    #[test]
    fn a_buffered_member_is_the_json_a_direct_read_gives() {
        let body = r#"{"value":[18446744073709551615,-9223372036854775808,1.0,1.50,1e300,-0.0,0,"é\u00e9\n\"",true,null,{"z":[],"a":{}}]}"#;
        #[derive(Default, Deserialize)]
        struct Buffered {
            #[serde(default, deserialize_with = "lenient")]
            value: Vec<Json>,
        }
        let direct: Json = serde_json::from_str(body).unwrap();
        let Some(Json::Array(items)) = direct.get("value").cloned() else {
            panic!("an array");
        };
        let buffered: Buffered = read(body.as_bytes()).unwrap();
        assert_eq!(buffered.value, items);
        assert_eq!(
            Json::Array(buffered.value).to_compact(),
            Json::Array(items).to_compact()
        );
    }

    /// A body `Json` refuses is not JSON to `read`, as to `Answer::json`.
    #[test]
    fn what_json_refuses_is_not_json() {
        let deep = format!("{}{}", "[".repeat(200), "]".repeat(200));
        for body in [
            r#"{"raw":"\ud800"}"#.to_owned(),
            r#"{"value":[1e999]}"#.to_owned(),
            r#"{"value":[1e400]}"#.to_owned(),
            format!(r#"{{"value":{deep}}}"#),
            format!(r#"{{"raw":{deep}}}"#),
            deep,
        ] {
            assert!(serde_json::from_str::<Json>(&body).is_err(), "{body}");
            assert_eq!(page(&body), None, "{body}");
        }
    }

    /// A key given twice reads as `Json` reads it: the last value.
    #[test]
    fn a_repeated_key_is_the_last_value() {
        #[derive(Debug, Default, PartialEq, Deserialize)]
        struct A {
            #[serde(default)]
            a: i64,
        }
        assert_eq!(read::<A>(br#"{"a":1,"a":2}"#), Some(A { a: 2 }));
        let page = page(r#"{"value":[1],"value":[2,3],"inner":{"name":"x","name":"y"}}"#).unwrap();
        assert_eq!(page.value, vec![2, 3]);
        assert_eq!(page.inner.name.as_deref(), Some("y"));
    }

    #[test]
    fn a_member_keeps_the_order_of_its_keys() {
        let page = page(r#"{"raw":{"b":1,"a":2}}"#).unwrap();
        assert_eq!(
            page.raw.get().map(Json::to_compact).as_deref(),
            Some(r#"{"b":1,"a":2}"#)
        );
        let page = self::page(r#"{"value":[1],"raw":{"b":1,"a":[{"z":1,"y":2}]}}"#).unwrap();
        assert_eq!(
            page.raw.get().map(Json::to_compact).as_deref(),
            Some(r#"{"b":1,"a":[{"z":1,"y":2}]}"#)
        );
    }

    /// What `read` did before it read the parsed `Json` itself: the value
    /// written out and read back as text.
    fn read_by_text<T>(body: &[u8]) -> Option<T>
    where
        T: DeserializeOwned + Default,
    {
        let json: Json = serde_json::from_slice(body).ok()?;
        if !matches!(json, Json::Object(_)) {
            return Some(T::default());
        }
        let text = serde_json::to_vec(&json).ok()?;
        Some(
            serde_json::from_slice::<Obj<T>>(&text)
                .map(|Obj(value)| value)
                .unwrap_or_default(),
        )
    }

    /// Every shape of member a platform's types read, so that a difference
    /// between the two reads shows in one of them.
    #[derive(Debug, Default, PartialEq, Deserialize)]
    struct Kitchen {
        #[serde(default)]
        flag: Option<bool>,
        #[serde(default)]
        small: Option<i8>,
        #[serde(default)]
        count: Option<u32>,
        #[serde(default)]
        signed: Option<i64>,
        #[serde(default)]
        unsigned: Option<u64>,
        #[serde(default)]
        wide: Option<u128>,
        #[serde(default)]
        wide_signed: Option<i128>,
        #[serde(default)]
        ratio: Option<f64>,
        #[serde(default)]
        single: Option<f32>,
        #[serde(default)]
        text: Option<String>,
        #[serde(default)]
        letter: Option<char>,
        #[serde(default)]
        list: Option<Vec<i64>>,
        #[serde(default)]
        pair: Option<(i64, String)>,
        #[serde(default)]
        by_number: Option<std::collections::BTreeMap<u32, i64>>,
        #[serde(default)]
        by_signed: Option<std::collections::BTreeMap<i64, Option<String>>>,
        #[serde(default)]
        by_flag: Option<std::collections::BTreeMap<bool, i64>>,
        #[serde(default)]
        by_text: Option<std::collections::BTreeMap<String, Json>>,
        #[serde(default)]
        kind: Option<Kind>,
        #[serde(default)]
        either: Option<Either>,
        #[serde(default)]
        unit: Option<()>,
        #[serde(default)]
        newtype: Option<Wrapped>,
        #[serde(default)]
        record: Option<Record>,
        #[serde(default)]
        strict: Option<Strict>,
        #[serde(default)]
        internal: Option<Internal>,
        #[serde(default)]
        adjacent: Option<Adjacent>,
        #[serde(default)]
        bytes: Option<serde::de::IgnoredAny>,
        #[serde(default)]
        raw: Member,
        #[serde(default, deserialize_with = "lenient")]
        soft: Vec<i64>,
        #[serde(default, deserialize_with = "object")]
        inner: Inner,
        #[serde(default, deserialize_with = "object_or_none")]
        maybe: Option<Inner>,
        #[serde(flatten)]
        rest: std::collections::BTreeMap<String, Json>,
    }

    #[derive(Debug, PartialEq, Deserialize)]
    #[serde(rename_all = "snake_case")]
    enum Kind {
        Plain,
        Counted(i64),
        Pair(i64, i64),
        Named { id: i64, label: Option<String> },
    }

    #[derive(Debug, PartialEq, Deserialize)]
    #[serde(tag = "t")]
    enum Internal {
        A { x: i64 },
        B { y: Option<String> },
        C,
    }

    #[derive(Debug, PartialEq, Deserialize)]
    #[serde(tag = "t", content = "c")]
    enum Adjacent {
        A(i64),
        B { y: Option<String> },
        C,
    }

    #[derive(Debug, PartialEq, Deserialize)]
    #[serde(untagged)]
    enum Either {
        Number(i64),
        Words(String),
        Listed(Vec<Either>),
        Mapped(std::collections::BTreeMap<String, Either>),
    }

    #[derive(Debug, PartialEq, Deserialize)]
    struct Wrapped(String);

    /// Read from an object, or from an array of its fields in order.
    #[derive(Debug, PartialEq, Deserialize)]
    struct Record {
        #[serde(default)]
        id: i64,
        #[serde(default)]
        name: String,
    }

    #[derive(Debug, PartialEq, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Strict {
        #[serde(default)]
        id: i64,
    }

    fn same(body: &str) {
        let direct: Option<Kitchen> = read(body.as_bytes());
        let by_text: Option<Kitchen> = read_by_text(body.as_bytes());
        assert_eq!(direct, by_text, "{body}");
        let direct: Option<Page> = read(body.as_bytes());
        let by_text: Option<Page> = read_by_text(body.as_bytes());
        assert_eq!(direct, by_text, "{body}");
    }

    /// A body `Json` accepts still reads: nesting up to serde_json's depth,
    /// in a member the type reads and in one it ignores, and a number past
    /// `u64`.
    #[test]
    fn a_body_json_accepts_still_reads() {
        let deep = |depth: usize| format!("{}{}", "[".repeat(depth), "]".repeat(depth));
        for depth in 1..=126 {
            let body = format!(r#"{{"raw":{},"other":{}}}"#, deep(depth), deep(depth));
            assert!(serde_json::from_str::<Json>(&body).is_ok(), "{depth}");
            let page: Page = read(body.as_bytes()).unwrap_or_default();
            assert!(matches!(page.raw, Member::Present(_)), "{depth}");
            same(&body);
        }
        // The boundary is Json's: a list 126 deep in the answer's member is read, 127 is not.
        let edge = format!(r#"{{"raw":{}}}"#, deep(126));
        assert!(page(&edge).is_some_and(|page| matches!(page.raw, Member::Present(_))));
        let past = format!(r#"{{"raw":{}}}"#, deep(127));
        assert_eq!(page(&past), None);

        let big = r#"{"raw":123456789012345678901234567890,"ratio":123456789012345678901234567890,"value":[1]}"#;
        let read = page(big).unwrap();
        assert_eq!(read.value, vec![1]);
        assert_eq!(
            read.raw.get(),
            Some(&Json::Float(1.234_567_890_123_456_8e29))
        );
        same(big);
    }

    /// An integer above `u64::MAX` is a float to `Json`, so a 128-bit
    /// field is not given it: the answer is the default, as it always was.
    #[test]
    fn a_128_bit_field_given_an_integer_above_u64_is_refused() {
        let kitchen: Kitchen =
            read(br#"{"wide":340282366920938463463374607431768211455}"#).unwrap();
        assert_eq!(kitchen, Kitchen::default());
        let kitchen: Kitchen = read(br#"{"wide_signed":-18446744073709551616}"#).unwrap();
        assert_eq!(kitchen, Kitchen::default());
        // Up to `u64::MAX` and down to `i64::MIN` they read.
        let kitchen: Kitchen =
            read(br#"{"wide":18446744073709551615,"wide_signed":-9223372036854775808}"#).unwrap();
        assert_eq!(kitchen.wide, Some(u128::from(u64::MAX)));
        assert_eq!(kitchen.wide_signed, Some(i128::from(i64::MIN)));
        same(r#"{"wide":340282366920938463463374607431768211455}"#);
        same(r#"{"wide":18446744073709551615,"wide_signed":-9223372036854775808}"#);
    }

    /// The bodies the two reads must agree on.
    const BODIES: &[&str] = &[
        r#"{}"#,
        r#"{"flag":true,"small":-128,"count":4294967295,"signed":-9223372036854775808,"unsigned":18446744073709551615}"#,
        r#"{"small":128}"#,
        r#"{"small":-129,"flag":false}"#,
        r#"{"count":4294967296}"#,
        r#"{"signed":9223372036854775808}"#,
        r#"{"unsigned":-1}"#,
        r#"{"signed":1.0}"#,
        r#"{"signed":1e2}"#,
        r#"{"signed":-0}"#,
        r#"{"ratio":1.50,"single":1.50}"#,
        r#"{"ratio":-0.0,"single":-0.0}"#,
        r#"{"ratio":1e300,"single":1e300}"#,
        r#"{"ratio":5e-324,"single":1e-50}"#,
        r#"{"ratio":123456789.12345679}"#,
        r#"{"ratio":7,"single":7}"#,
        r#"{"ratio":-7}"#,
        r#"{"ratio":"7"}"#,
        r#"{"ratio":18446744073709551615}"#,
        r#"{"ratio":123456789012345678901234567890}"#,
        r#"{"ratio":1E+2,"raw":1E-2}"#,
        r#"{"text":"éé\n\"\\\/\b\f\r\t\u0001","letter":"x"}"#,
        r#"{"text":"😀  "}"#,
        r#"{"letter":"xy"}"#,
        r#"{"letter":""}"#,
        r#"{"text":5}"#,
        r#"{"text":null,"flag":null,"list":null,"record":null}"#,
        r#"{"list":[1,2,3],"pair":[5,"x"]}"#,
        r#"{"list":[1,"x"]}"#,
        r#"{"pair":[5]}"#,
        r#"{"pair":[5,"x",6]}"#,
        r#"{"list":{"a":1}}"#,
        r#"{"by_number":{"1":2,"30":4},"by_signed":{"-1":"a","2":null}}"#,
        r#"{"by_number":{"a":2}}"#,
        r#"{"by_number":{"+1":2}}"#,
        r#"{"by_number":{" 1":2}}"#,
        r#"{"by_number":{"1 ":2}}"#,
        r#"{"by_number":{"01":2}}"#,
        r#"{"by_number":{"-1":2}}"#,
        r#"{"by_number":{"1.5":2}}"#,
        r#"{"by_number":{"1e2":2}}"#,
        r#"{"by_number":{"":2}}"#,
        r#"{"by_signed":{"-0":"a"}}"#,
        r#"{"by_flag":{"true":1,"false":2}}"#,
        r#"{"by_flag":{"True":1}}"#,
        r#"{"by_text":{"z":1,"a":[1,{"b":null}],"m":"é"}}"#,
        r#"{"by_text":{"z":1,"a":2,"z":3}}"#,
        r#"{"kind":"plain"}"#,
        r#"{"kind":"other"}"#,
        r#"{"kind":{"plain":null}}"#,
        r#"{"kind":{"plain":1}}"#,
        r#"{"kind":{"counted":5}}"#,
        r#"{"kind":{"counted":"5"}}"#,
        r#"{"kind":"counted"}"#,
        r#"{"kind":{"pair":[1,2]}}"#,
        r#"{"kind":{"pair":[1,2,3]}}"#,
        r#"{"kind":{"pair":{"a":1}}}"#,
        r#"{"kind":{"named":{"id":1,"label":"x"}}}"#,
        r#"{"kind":{"named":[1,"x"]}}"#,
        r#"{"kind":{"named":{"id":1},"plain":null}}"#,
        r#"{"kind":{}}"#,
        r#"{"kind":5}"#,
        r#"{"either":5}"#,
        r#"{"either":"x"}"#,
        r#"{"either":[1,"a",[2],{"k":3}]}"#,
        r#"{"either":{"k":{"j":[1,2.5]}}}"#,
        r#"{"either":true}"#,
        r#"{"either":null}"#,
        r#"{"unit":null}"#,
        r#"{"unit":0}"#,
        r#"{"newtype":"x"}"#,
        r#"{"newtype":1}"#,
        r#"{"record":{"id":1,"name":"n","more":[1]}}"#,
        r#"{"record":[1,"n"]}"#,
        r#"{"record":[1]}"#,
        r#"{"record":[1,"n",2]}"#,
        r#"{"record":"x"}"#,
        r#"{"strict":{"id":1}}"#,
        r#"{"strict":{"id":1,"extra":2}}"#,
        r#"{"strict":[1]}"#,
        r#"{"internal":{"t":"A","x":1}}"#,
        r#"{"internal":{"t":"B","y":"s"}}"#,
        r#"{"internal":{"t":"C"}}"#,
        r#"{"internal":{"t":1}}"#,
        r#"{"internal":{"t":0,"x":1}}"#,
        r#"{"internal":{"t":[0,0]}}"#,
        r#"{"internal":{"t":[1,"n"]}}"#,
        r#"{"internal":{"t":null}}"#,
        r#"{"internal":{"t":true,"y":"s"}}"#,
        r#"{"internal":{"t":1.5}}"#,
        r#"{"internal":{"x":1}}"#,
        r#"{"adjacent":{"t":"A","c":5}}"#,
        r#"{"adjacent":{"t":"B","c":{"y":"s"}}}"#,
        r#"{"adjacent":{"c":5,"t":"A"}}"#,
        r#"{"adjacent":{"t":"C"}}"#,
        r#"{"adjacent":{"t":1,"c":{"y":"s"}}}"#,
        r#"{"adjacent":{"t":0,"c":5}}"#,
        r#"{"adjacent":{"t":[1,"n"],"c":{}}}"#,
        r#"{"adjacent":{"t":"A"}}"#,
        r#"{"adjacent":{"c":5}}"#,
        r#"{"adjacent":["A",5]}"#,
        r#"{"kind":{"0":5}}"#,
        r#"{"kind":{"1":[1,2]}}"#,
        r#"{"strict":{"1":1}}"#,
        r#"{"bytes":{"a":[1,2,{"b":null}]}}"#,
        r#"{"raw":null}"#,
        r#"{"raw":[1.50,-0.0,1e300,18446744073709551615,{"z":1,"a":2}]}"#,
        r#"{"soft":[1,2],"inner":{"name":"n"},"maybe":{"name":"m"}}"#,
        r#"{"soft":"x","inner":[1],"maybe":5}"#,
        r#"{"soft":[1,"x"],"inner":{"name":5},"maybe":null}"#,
        r#"{"extra":1,"other":[1,2],"zz":{"b":1,"a":2},"flag":true}"#,
        r#"{"a":1,"flag":true,"a":2,"flag":false}"#,
        r#"{"é":1,"é":2,"😀":3}"#,
        r#"[1]"#,
        r#"null"#,
        r#"7"#,
        r#""x""#,
        r#"{"flag":true} trailing"#,
        r#"<html>"#,
        r#""#,
    ];

    /// The two reads agree on every body: the cases above, and the
    /// numbers, strings, shapes and keys a platform's answer holds.
    #[test]
    fn the_direct_read_is_the_read_of_the_text() {
        for body in BODIES {
            same(body);
        }
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self, below: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from(self.0 >> 33).unwrap_or(0) % below
        }
    }
    const KEYS: &[&str] = &[
        "internal",
        "adjacent",
        "t",
        "c",
        "y",
        "flag",
        "small",
        "count",
        "signed",
        "unsigned",
        "wide",
        "wide_signed",
        "ratio",
        "single",
        "text",
        "letter",
        "list",
        "pair",
        "by_number",
        "by_signed",
        "by_flag",
        "by_text",
        "kind",
        "either",
        "unit",
        "newtype",
        "record",
        "strict",
        "bytes",
        "raw",
        "soft",
        "inner",
        "maybe",
        "name",
        "id",
        "label",
        "plain",
        "counted",
        "named",
        "x",
    ];
    const NUMBERS: &[&str] = &[
        "0",
        "-0",
        "1",
        "-1",
        "127",
        "128",
        "-129",
        "4294967295",
        "4294967296",
        "9223372036854775807",
        "9223372036854775808",
        "-9223372036854775808",
        "-9223372036854775809",
        "18446744073709551615",
        "18446744073709551616",
        "340282366920938463463374607431768211456",
        "1.0",
        "1.50",
        "-0.0",
        "0.1",
        "1e300",
        "1E-300",
        "2.5e3",
        "123456789.12345679",
        "5e-324",
        "1e308",
    ];
    const STRINGS: &[&str] = &[
        r#""""#,
        r#""x""#,
        r#""é""#,
        r#""é\n\"""#,
        r#""😀""#,
        r#""1""#,
        r#""-1""#,
        r#""true""#,
        r#""plain""#,
        r#""counted""#,
        r#""named""#,
        r#""a b""#,
    ];
    fn generated_value(rng: &mut Rng, depth: usize) -> String {
        let top = if depth >= 4 { 5 } else { 8 };
        match rng.next(top) {
            0 => "null".into(),
            1 => ["true", "false"][rng.next(2)].into(),
            2 | 3 => NUMBERS[rng.next(NUMBERS.len())].into(),
            4 | 5 => STRINGS[rng.next(STRINGS.len())].into(),
            6 => {
                let items: Vec<String> = (0..rng.next(4))
                    .map(|_| generated_value(rng, depth + 1))
                    .collect();
                format!("[{}]", items.join(","))
            }
            _ => generated_object(rng, depth + 1),
        }
    }
    fn generated_object(rng: &mut Rng, depth: usize) -> String {
        let members: Vec<String> = (0..rng.next(6))
            .map(|_| {
                let key = if rng.next(5) == 0 {
                    NUMBERS[rng.next(NUMBERS.len())].to_owned()
                } else {
                    KEYS[rng.next(KEYS.len())].to_owned()
                };
                format!("\"{key}\":{}", generated_value(rng, depth))
            })
            .collect();
        format!("{{{}}}", members.join(","))
    }

    /// A seeded stream of bodies built from the pieces above, which the two
    /// reads must also agree on.
    #[test]
    fn the_direct_read_is_the_read_of_the_text_on_generated_bodies() {
        let mut rng = Rng(0x00C0_FFEE);
        let mut read_some = 0;
        for _ in 0..20_000 {
            let body = generated_object(&mut rng, 0);
            same(&body);
            if read::<Kitchen>(body.as_bytes()).is_some_and(|k| k != Kitchen::default()) {
                read_some += 1;
            }
        }
        // The stream reaches typed members: it is not all refusals.
        assert!(read_some > 1_000, "{read_some}");
    }

    /// Before and after, on a multi-megabyte answer: `cargo test -p
    /// opentide-connectors --release reply::tests::throughput -- --ignored
    /// --nocapture`.
    #[test]
    #[ignore = "a measurement, run in release"]
    #[expect(clippy::cast_precision_loss, reason = "a measurement")]
    fn throughput() {
        #[derive(Default, Deserialize)]
        struct Row {
            #[serde(default)]
            id: i64,
            #[serde(default)]
            name: String,
            #[serde(default)]
            score: f64,
            #[serde(default)]
            tags: Vec<String>,
        }
        #[derive(Default, Deserialize)]
        struct Answer {
            #[serde(default)]
            rows: Vec<Row>,
            #[serde(default)]
            next: Option<String>,
        }
        let mut body = String::from(r#"{"next":"abc","rows":["#);
        for i in 0..40_000 {
            if i > 0 {
                body.push(',');
            }
            body.push_str(&format!(
                r#"{{"id":{i},"name":"rule number {i} é","score":{i}.25,"tags":["a","b","c"],"ignored":{{"k":[1,2,3,{{"x":"yy"}}],"s":"some longer text to skip"}}}}"#
            ));
        }
        body.push_str("]}");
        let bytes = body.as_bytes();
        let time = |name: &str, read: fn(&[u8]) -> Option<Answer>| {
            let mut best = std::time::Duration::MAX;
            for _ in 0..7 {
                let start = std::time::Instant::now();
                let answer = read(bytes).unwrap();
                best = best.min(start.elapsed());
                assert_eq!(answer.rows.len(), 40_000);
                let last = &answer.rows[39_999];
                assert_eq!(last.id, 39_999);
                assert!(last.name.starts_with("rule number"));
                assert!((last.score - 39_999.25).abs() < 1e-9);
                assert_eq!(last.tags.len(), 3);
                assert_eq!(answer.next.as_deref(), Some("abc"));
            }
            println!("{name}: {:.1} MB in {best:?}", bytes.len() as f64 / 1e6);
        };
        let parse_only = |bytes: &[u8]| {
            serde_json::from_slice::<Json>(bytes)
                .ok()
                .map(|_| Answer::default())
        };
        let mut best = std::time::Duration::MAX;
        for _ in 0..7 {
            let start = std::time::Instant::now();
            let _ = parse_only(bytes);
            best = best.min(start.elapsed());
        }
        println!("parse to Json only: {best:?}");
        time("through text", read_by_text::<Answer>);
        time("straight from Json", read::<Answer>);
    }
}
