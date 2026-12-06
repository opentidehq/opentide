//! The fields the field-query generators read (#2771): the catalogs of the
//! engines that check them, read once and shared. Kibana KQL and Elastic's
//! Lucene read ECS (`opentide_ecs`), the Carbon Black dialect its process search
//! fields (`opentide_lucene::carbon_black`), Graylog its message fields
//! (`opentide_lucene::graylog`), Datadog its reserved and standard attributes
//! (`opentide_datadog::catalog`).

use std::sync::OnceLock;

/// What a field holds, as far as a value written for it goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// Words: keywords, text, wildcards.
    Text,
    /// A whole or a decimal number.
    Number,
    /// `true` or `false`.
    Boolean,
    /// A date.
    Date,
    /// An IP address.
    Ip,
}

/// A field a query can name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    /// The name, as written in a query.
    pub name: String,
    /// What it holds.
    pub kind: Kind,
}

/// A name a query can write without quoting: letters, digits, `_`, `.`.
fn plain(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
}

fn field(name: &str, kind: Kind) -> Option<Field> {
    plain(name).then(|| Field {
        name: name.to_owned(),
        kind,
    })
}

/// ECS's fields that hold a value (an object or a geo point is no field to
/// search).
pub fn ecs() -> &'static [Field] {
    static FIELDS: OnceLock<Vec<Field>> = OnceLock::new();
    FIELDS.get_or_init(|| {
        opentide_ecs::fields()
            .iter()
            .filter_map(|f| {
                let kind = match f.type_name.as_str() {
                    "long" | "float" | "double" | "scaled_float" | "integer" | "short" => {
                        Kind::Number
                    }
                    "date" => Kind::Date,
                    "boolean" => Kind::Boolean,
                    "ip" => Kind::Ip,
                    "object" | "nested" | "flattened" | "geo_point" => return None,
                    _ => Kind::Text,
                };
                field(&f.name, kind)
            })
            .collect()
    })
}

/// Carbon Black Cloud's process search fields.
pub fn carbon_black() -> &'static [Field] {
    static FIELDS: OnceLock<Vec<Field>> = OnceLock::new();
    FIELDS.get_or_init(|| {
        opentide_lucene::carbon_black::fields()
            .iter()
            .filter_map(|f| {
                let kind = match f.kind.as_str() {
                    "integer" => Kind::Number,
                    "boolean" => Kind::Boolean,
                    "datetime" => Kind::Date,
                    "ipv4" | "ipv6" => Kind::Ip,
                    _ => Kind::Text,
                };
                field(&f.name, kind)
            })
            .collect()
    })
}

/// Graylog's built-in message fields.
pub fn graylog() -> &'static [Field] {
    static FIELDS: OnceLock<Vec<Field>> = OnceLock::new();
    FIELDS.get_or_init(|| {
        opentide_lucene::graylog::MESSAGE_FIELDS
            .iter()
            .filter_map(|(name, _)| {
                field(
                    name,
                    if *name == "timestamp" {
                        Kind::Date
                    } else {
                        Kind::Text
                    },
                )
            })
            .collect()
    })
}

/// Datadog's attributes as a query writes them: a reserved attribute by its
/// bare name (`host`), a standard one with an `@` (`@network.client.ip`).
pub fn datadog() -> &'static [Field] {
    static FIELDS: OnceLock<Vec<Field>> = OnceLock::new();
    FIELDS.get_or_init(|| {
        let catalog = opentide_datadog::catalog::Catalog::cached();
        // The catalog types an address `string`: an attribute named `ip`, or
        // ending in `.ip` or `_ip`, holds one.
        let kind = |name: &str, ty: &str| match ty {
            "number" | "integer" => Some(Kind::Number),
            "boolean" => Some(Kind::Boolean),
            "string" if name.rsplit(['.', '_']).next() == Some("ip") => Some(Kind::Ip),
            "string" => Some(Kind::Text),
            _ => None,
        };
        let reserved = catalog
            .reserved
            .iter()
            .filter_map(|a| field(&a.name, kind(&a.name, &a.ty)?));
        let standard = catalog.attributes.iter().filter_map(|a| {
            let mut found = field(&a.name, kind(&a.name, &a.ty)?)?;
            found.name.insert(0, '@');
            Some(found)
        });
        reserved.chain(standard).collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_catalog_has_fields_of_the_kinds_its_queries_need() {
        assert!(ecs().len() > 1000, "{}", ecs().len());
        assert!(ecs().iter().any(|f| f.name == "process.name"));
        for kind in [
            Kind::Text,
            Kind::Number,
            Kind::Boolean,
            Kind::Date,
            Kind::Ip,
        ] {
            assert!(ecs().iter().any(|f| f.kind == kind), "ECS has no {kind:?}");
        }
        assert!(carbon_black().iter().any(|f| f.name == "process_name"));
        assert!(graylog().iter().any(|f| f.name == "message"));
        assert!(datadog().iter().any(|f| f.name == "host"));
        assert!(datadog().iter().any(|f| f.name.starts_with('@')));
        assert!(
            datadog().iter().any(|f| f.kind == Kind::Ip),
            "no Datadog attribute holds an address"
        );
        for fields in [ecs(), carbon_black(), graylog(), datadog()] {
            assert!(fields.iter().any(|f| f.kind == Kind::Text));
        }
        for fields in [ecs(), carbon_black(), datadog()] {
            assert!(fields.iter().any(|f| f.kind == Kind::Number));
        }
    }
}
