//! A value of any shape, kept as the node the document holds: an `Any`
//! (`DetectionRule.platforms`), and the platform blocks until their
//! models arrive (UC-1.4, #810).

use std::borrow::Cow;
use std::cell::Cell;
use std::fmt;

use schemars::{JsonSchema, Schema, SchemaGenerator, json_schema};
use serde::de::{self, Deserialize, DeserializeSeed, Deserializer, MapAccess, SeqAccess, Visitor};
use serde::ser::{self, Serialize, SerializeMap, SerializeSeq, Serializer};

use crate::from_node::{Context, FromNode, Visits};
use crate::tree::{Builder, Node, NodeRef, Scalar, Value};

/// Any YAML value, unchecked. Two values are equal when their trees are,
/// wherever they sit in their documents ([`Node::same_value`]).
#[derive(Debug, Clone)]
pub struct Any(pub NodeRef);

impl Any {
    /// The YAML tree the value holds, its positions included.
    #[must_use]
    pub fn node(&self) -> Node<'_> {
        self.0.node()
    }
}

impl PartialEq for Any {
    fn eq(&self, other: &Self) -> bool {
        self.0.node().same_value(other.0.node())
    }
}

impl FromNode for Any {
    fn from_node(node: Node<'_>, _cx: &mut Context) -> Option<Self> {
        Some(Self(node.to_ref()))
    }
}

impl JsonSchema for Any {
    fn schema_name() -> Cow<'static, str> {
        "Any".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!(true)
    }
}

/// One node as serde data: the same shape the document has.
///
/// The walk enters each node through the shared [`Visits`], with the tree's
/// [`Node::expansion_bound`] as its budget (#2625): at least every node it
/// meets, so nothing a loader made is refused; past it, the serializer gets
/// an error and the walk enters nothing more.
struct AsData<'a, 'v>(Node<'a>, &'v Cell<Visits>);

impl Serialize for AsData<'_, '_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut visits = self.1.get();
        let entered = visits.enter();
        self.1.set(visits);
        if !entered {
            return Err(ser::Error::custom(format_args!(
                "the value expands to more than {} nodes",
                visits.limit_count()
            )));
        }
        match self.0.value() {
            Value::Null => serializer.serialize_unit(),
            Value::Bool(flag) => serializer.serialize_bool(flag),
            Value::Int(integer) => serializer.serialize_i64(integer),
            Value::Float(float) => serializer.serialize_f64(float),
            // A TOML date-time (configuration files only) as written, as
            // `configuration::merge` gives it.
            Value::Str(text) | Value::Datetime(text) => serializer.serialize_str(text),
            Value::Seq(items) => {
                let mut seq = serializer.serialize_seq(Some(items.len()))?;
                for item in items {
                    seq.serialize_element(&AsData(item, self.1))?;
                }
                seq.end()
            }
            Value::Map(entries) => {
                let mut map = serializer.serialize_map(Some(entries.len()))?;
                for entry in entries.iter() {
                    map.serialize_entry(&AsData(entry.key, self.1), &AsData(entry.value, self.1))?;
                }
                map.end()
            }
        }
    }
}

/// `node` as serde data, entering at most `visits`' limit of nodes.
fn serialize_within<S: Serializer>(
    node: Node<'_>,
    visits: &Cell<Visits>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    AsData(node, visits).serialize(serializer)
}

impl Serialize for Any {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let node = self.0.node();
        serialize_within(node, &Cell::new(Visits::for_node(node)), serializer)
    }
}

/// Reads one value of any shape into the builder, in document order; every
/// node sits at [`crate::node::Mark::default`].
struct Seed<'b>(&'b mut Builder);

impl<'de> DeserializeSeed<'de> for Seed<'_> {
    type Value = ();

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for Seed<'_> {
    type Value = ();

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("any value")
    }

    fn visit_unit<E: de::Error>(self) -> Result<Self::Value, E> {
        self.0.scalar(Scalar::Null);
        Ok(())
    }

    fn visit_none<E: de::Error>(self) -> Result<Self::Value, E> {
        self.0.scalar(Scalar::Null);
        Ok(())
    }

    fn visit_some<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_any(self)
    }

    fn visit_bool<E: de::Error>(self, flag: bool) -> Result<Self::Value, E> {
        self.0.scalar(Scalar::Bool(flag));
        Ok(())
    }

    fn visit_i64<E: de::Error>(self, integer: i64) -> Result<Self::Value, E> {
        self.0.scalar(Scalar::Int(integer));
        Ok(())
    }

    fn visit_u64<E: de::Error>(self, integer: u64) -> Result<Self::Value, E> {
        let integer = i64::try_from(integer).map_err(|_| E::custom("an integer beyond 64 bits"))?;
        self.0.scalar(Scalar::Int(integer));
        Ok(())
    }

    fn visit_f64<E: de::Error>(self, float: f64) -> Result<Self::Value, E> {
        self.0.scalar(Scalar::Float(float));
        Ok(())
    }

    fn visit_str<E: de::Error>(self, text: &str) -> Result<Self::Value, E> {
        self.0.scalar(Scalar::Str(text));
        Ok(())
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        self.0.seq();
        while seq.next_element_seed(Seed(&mut *self.0))?.is_some() {}
        self.0.end();
        Ok(())
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        self.0.map();
        while map.next_key_seed(Seed(&mut *self.0))?.is_some() {
            map.next_value_seed(Seed(&mut *self.0))?;
        }
        self.0.end();
        Ok(())
    }
}

impl<'de> Deserialize<'de> for Any {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let mut builder = Builder::new();
        Seed(&mut builder).deserialize(deserializer)?;
        builder.finish().map(Self).map_err(de::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::load;

    fn scalar(scalar: Scalar<'_>) -> NodeRef {
        let mut builder = Builder::new();
        builder.scalar(scalar);
        builder.finish().unwrap()
    }

    #[test]
    fn a_walk_past_its_budget_stops_at_the_budget() {
        let bomb = load(
            "a: &a [x, x, x, x, x, x, x, x, x, x]\n\
             b: &b [*a, *a, *a, *a, *a, *a, *a, *a, *a, *a]\n\
             c: [*b, *b, *b, *b, *b, *b, *b, *b, *b, *b]\n",
        )
        .unwrap();
        let c = bomb.root_node().unwrap().get("c").unwrap();
        let visits = Cell::new(Visits::new(50));
        let mut out = Vec::new();
        let refused =
            serialize_within(c, &visits, &mut serde_json::Serializer::new(&mut out)).unwrap_err();
        assert_eq!(visits.get().entered_count(), 50);
        assert!(
            refused
                .to_string()
                .contains("expands to more than 50 nodes"),
            "{refused}"
        );
        // Within the tree's own bound, the whole tree is written.
        let whole = serde_json::to_value(Any(c.to_ref())).unwrap();
        assert_eq!(whole.to_string().matches('x').count(), 1000);
    }

    #[test]
    fn equal_trees_at_different_places_are_equal() {
        let a = load("x: [1, {b: c}]\n").unwrap();
        let b = load("\n\nx:\n  - 1\n  - b: c\n").unwrap();
        let a = Any(a.root_ref().unwrap());
        let b = Any(b.root_ref().unwrap());
        assert_eq!(a, b);
        let c = load("x: [1, {b: d}]\n").unwrap();
        assert_ne!(a, Any(c.root_ref().unwrap()));
    }

    /// A shorter list or map is not equal to a longer one that starts the
    /// same (`zip` alone stops at the shorter side).
    #[test]
    fn a_prefix_is_not_equal_to_the_longer_tree() {
        let any = |text: &str| Any(load(text).unwrap().root_ref().unwrap());
        assert_ne!(any("[1]\n"), any("[1, 2]\n"));
        assert_ne!(any("[1, 2]\n"), any("[1]\n"));
        assert_ne!(any("{a: 1}\n"), any("{a: 1, b: 2}\n"));
        assert_ne!(any("{a: 1, b: 2}\n"), any("{a: 1}\n"));
        assert_ne!(any("[]\n"), any("[1]\n"));
    }

    #[test]
    fn an_integer_beyond_i64_does_not_read() {
        let error = serde_json::from_value::<Any>(serde_json::json!(u64::MAX)).unwrap_err();
        assert!(
            error.to_string().contains("an integer beyond 64 bits"),
            "{error}"
        );
        let edge =
            serde_json::from_value::<Any>(serde_json::json!(i64::MAX.unsigned_abs())).unwrap();
        assert_eq!(edge, Any(scalar(Scalar::Int(i64::MAX))));
    }

    #[test]
    fn written_and_read_back_through_serde() {
        let document = load("a: 1\nb: [true, null, 1.5, text]\nc: {d: e}\n").unwrap();
        let any = Any(document.root_ref().unwrap());
        let json = serde_json::to_value(&any).unwrap();
        assert_eq!(
            json,
            serde_json::json!({"a": 1, "b": [true, null, 1.5, "text"], "c": {"d": "e"}})
        );
        let back: Any = serde_json::from_value(json).unwrap();
        assert_eq!(back, any);
    }

    #[test]
    fn a_toml_date_time_is_written_as_text() {
        let any = Any(scalar(Scalar::Datetime("1979-05-27T07:32:00Z")));
        assert_eq!(
            serde_json::to_value(&any).unwrap(),
            serde_json::json!("1979-05-27T07:32:00Z")
        );
    }

    #[test]
    fn a_value_no_visitor_reads_names_what_any_takes() {
        // #1614: bytes are no value of a document; the error says what an
        // `Any` expects.
        use serde::de::value::{BytesDeserializer, Error};
        let error = Any::deserialize(BytesDeserializer::<Error>::new(b"x")).unwrap_err();
        assert!(error.to_string().ends_with("expected any value"), "{error}");
    }
}
