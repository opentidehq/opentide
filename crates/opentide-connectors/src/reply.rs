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
#[derive(Debug, Default)]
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
#[derive(Debug, Default)]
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
/// duplicate. The typed read is then of that value, re-encoded.
pub(crate) fn read<T>(body: &[u8]) -> Option<T>
where
    T: DeserializeOwned + Default,
{
    let json: Json = serde_json::from_slice(body).ok()?;
    if !matches!(json, Json::Object(_)) {
        return Some(T::default());
    }
    // An object `Json` serialises is JSON the typed read accepts; should the
    // type refuse the members, the answer is the default, as before.
    let text = serde_json::to_vec(&json).ok()?;
    Some(
        serde_json::from_slice::<Obj<T>>(&text)
            .map(|Obj(value)| value)
            .unwrap_or_default(),
    )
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
}
