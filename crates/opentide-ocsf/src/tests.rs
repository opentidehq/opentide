use super::*;

fn ok(path: &str) -> Resolved {
    resolve(path).unwrap_or_else(|e| panic!("{path}: {e:?}"))
}

fn values(r: &Resolved) -> Vec<String> {
    r.enum_values().iter().map(|v| v.value.clone()).collect()
}

#[test]
fn the_catalog_states_its_pin() {
    let c = catalog();
    assert_eq!(c.version(), "1.10.0");
    assert_eq!(c.release(), "v1.10.0");
    assert_eq!(c.commit().len(), 40);
    assert!(std::ptr::eq(c, catalog()));
}

#[test]
fn classes_and_categories_are_found_by_uid_and_name() {
    let auth = class_by_uid(3002).expect("3002");
    assert_eq!(auth.name, "authentication");
    assert_eq!(auth.caption, "Authentication");
    assert_eq!(auth.category, "iam");
    assert_eq!(class_by_name("authentication").map(|c| c.uid), Some(3002));
    assert_eq!(class_by_uid(0).map(|c| c.name.as_str()), Some("base_event"));
    assert!(class_by_uid(3999).is_none());
    assert!(class_by_name("Authentication").is_none(), "names are exact");
    let iam = category_by_uid(3).expect("iam");
    assert_eq!(iam.name, "iam");
    assert!(category_by_uid(9).is_none());
    assert!(auth.attributes.iter().any(|a| a == "src_endpoint"));
    assert!(
        auth.attributes.iter().any(|a| a == "cloud"),
        "profiles resolved"
    );
    assert!(
        auth.attributes.iter().any(|a| a == "severity_id"),
        "extends resolved"
    );
}

#[test]
fn a_class_has_its_own_attributes_sorted() {
    for class in catalog().classes() {
        assert!(
            class.attributes.windows(2).all(|w| w[0] < w[1]),
            "{} sorted",
            class.name
        );
    }
    for object in catalog().objects() {
        assert!(
            object.attributes.windows(2).all(|w| w[0] < w[1]),
            "{} sorted",
            object.name
        );
    }
}

#[test]
fn the_dictionary_covers_every_name_and_every_object_type() {
    let c = catalog();
    for class in c.classes() {
        for name in &class.attributes {
            assert!(c.attribute(name).is_some(), "{}: {name}", class.name);
        }
    }
    for object in c.objects() {
        for name in &object.attributes {
            assert!(c.attribute(name).is_some(), "{}: {name}", object.name);
        }
    }
    for attribute in c.attributes() {
        let known = c.base_by_type.contains_key(&attribute.type_name)
            || c.object(&attribute.type_name).is_some()
            || attribute.type_name == "object";
        assert!(known, "{}: type {}", attribute.name, attribute.type_name);
    }
}

#[test]
fn a_path_resolves_to_its_type_and_container() {
    let ip = ok("src_endpoint.ip");
    assert_eq!(ip.kind, ValueKind::String);
    assert_eq!(ip.container, Container::Object("network_endpoint"));
    assert!(!ip.free_form);
    assert_eq!(ip.name(), "ip");
    assert_eq!(ip.type_label(), "string (ip_t)");
    let port = ok("dst_endpoint.port");
    assert_eq!(port.kind, ValueKind::Integer);
    assert_eq!(port.type_label(), "integer (port_t)");
    let time = ok("time");
    assert_eq!(time.kind, ValueKind::Long);
    assert_eq!(time.container, Container::Root);
    assert_eq!(ok("actor.user.name").kind, ValueKind::String);
    assert_eq!(ok("actor.user").kind, ValueKind::Object("user"));
    assert_eq!(ok("actor.user").type_label(), "object (user)");
    assert_eq!(ok("is_mfa").kind, ValueKind::Boolean);
}

#[test]
fn an_array_is_transparent() {
    let name = ok("evidences.actor.user.name");
    assert_eq!(name.kind, ValueKind::String);
    assert!(ok("evidences").attribute.array);
    assert_eq!(ok("evidences").type_label(), "object (evidences)[]");
    assert_eq!(ok("file.hashes.value").kind, ValueKind::String);
    assert_eq!(ok("observables.name").kind, ValueKind::String);
}

#[test]
fn a_free_form_attribute_accepts_any_child() {
    let any = ok("unmapped.anything.at.all");
    assert!(any.free_form);
    assert_eq!(any.attribute.name, "unmapped");
    assert!(any.enum_values().is_empty());
    assert!(any.caption_values().is_none());
    assert!(any.sibling().is_none());
    assert!(!ok("unmapped").free_form);
}

#[test]
fn an_unknown_root_attribute_names_its_near_miss() {
    let err = resolve("class_uidd").expect_err("typo");
    assert_eq!(err.segment_index, 0);
    assert_eq!(err.segment, "class_uidd");
    assert_eq!(err.parent, None);
    assert!(!err.parent_is_scalar);
    assert_eq!(err.suggestion.as_deref(), Some("class_uid"));
    let err = resolve("severty_id").expect_err("typo");
    assert_eq!(err.suggestion.as_deref(), Some("severity_id"));
    let err = resolve("Class_UID").expect_err("case");
    assert_eq!(err.suggestion.as_deref(), Some("class_uid"));
}

#[test]
fn a_nested_miss_replaces_only_its_segment() {
    let err = resolve("src_endpoint.ipp").expect_err("typo");
    assert_eq!(err.segment_index, 1);
    assert_eq!(err.parent, Some("network_endpoint"));
    assert_eq!(err.suggestion.as_deref(), Some("src_endpoint.ip"));
    let err = resolve("actor.usr.name").expect_err("typo");
    assert_eq!(err.segment_index, 1);
    assert_eq!(err.suggestion.as_deref(), Some("actor.user.name"));
    let err = resolve("src_endpont.ip").expect_err("typo");
    assert_eq!(err.segment_index, 0);
    assert_eq!(err.suggestion.as_deref(), Some("src_endpoint.ip"));
}

#[test]
fn a_far_name_has_no_suggestion() {
    let err = resolve("frobnicate").expect_err("unknown");
    assert_eq!(err.suggestion, None);
    let err = resolve("src_endpoint.zzzzz").expect_err("unknown");
    assert_eq!(err.suggestion, None);
    assert_eq!(err.parent, Some("network_endpoint"));
}

#[test]
fn a_scalar_has_no_children() {
    let err = resolve("class_uid.x").expect_err("scalar");
    assert!(err.parent_is_scalar);
    assert_eq!(err.segment_index, 1);
    assert_eq!(err.suggestion, None);
    assert!(resolve("src_endpoint.ip.x").is_err());
}

#[test]
fn first_miss_is_the_segment_resolve_fails_at() {
    // Every path: the verdict and the index are `resolve`'s, with no error built.
    for path in [
        "class_uid",
        "src_endpoint.ip",
        "actor.user.name",
        "unmapped.a.b",
        "class_uidd",
        "src_endpoint.ipp",
        "actor.usr.name",
        "src_endpont.ip",
        "frobnicate",
        "class_uid.x",
        "src_endpoint.ip.x",
        "",
        "src_endpoint.",
        ".ip",
    ] {
        assert_eq!(
            first_miss(path),
            resolve(path).err().map(|e| e.segment_index),
            "{path:?}"
        );
    }
    assert_eq!(first_miss("src_endpoint.ipp"), Some(1));
    assert_eq!(first_miss("src_endpoint.ip"), None);
}

#[test]
fn an_empty_segment_is_not_an_attribute() {
    assert!(resolve("").is_err());
    assert!(resolve("src_endpoint.").is_err());
    assert!(resolve(".ip").is_err());
}

#[test]
fn near_miss_keeps_the_house_threshold() {
    // One edit under sixteen characters, two from sixteen.
    assert_eq!(near_miss("abcdef", ["abcdeg", "zzzzzz"]), Some("abcdeg"));
    assert_eq!(near_miss("abcdef", ["abcdgg"]), None);
    assert_eq!(
        near_miss("abcdefghijklmnop", ["abcdefghijklmnxx"]),
        Some("abcdefghijklmnxx")
    );
    assert_eq!(near_miss("abcdefghijklmno", ["abcdefghijklmxx"]), None);
    // A swapped pair is one edit; the case is ignored.
    assert_eq!(near_miss("abdcef", ["abcdef"]), Some("abcdef"));
    assert_eq!(near_miss("ABCDEF", ["abcdef"]), Some("abcdef"));
    assert_eq!(near_miss("abcdef", []), None);
    // The shared ordering chooses among the candidates within the threshold.
    assert_eq!(near_miss("abcde", ["abcdx", "abcdy"]), Some("abcdx"));
}

#[test]
fn children_lists_the_attributes_under_a_path() {
    let names =
        |path: &str| -> Vec<&str> { children(path).iter().map(|a| a.name.as_str()).collect() };
    let root = names("");
    assert!(root.contains(&"class_uid") && root.contains(&"src_endpoint"));
    assert!(root.windows(2).all(|w| w[0] < w[1]));
    assert_eq!(root.len(), catalog().root_attributes().len());
    let endpoint = names("src_endpoint");
    assert!(endpoint.contains(&"ip") && endpoint.contains(&"port"));
    assert!(!endpoint.contains(&"class_uid"));
    assert!(names("actor.user").contains(&"email_addr"));
    assert!(names("evidences").contains(&"actor"));
    assert!(names("class_uid").is_empty(), "a scalar");
    assert!(names("unmapped").is_empty(), "free-form");
    assert!(names("nope").is_empty(), "outside the schema");
}

#[test]
fn the_ids_have_their_enums() {
    let severity = ok("severity_id");
    assert_eq!(values(&severity), ["0", "1", "2", "3", "4", "5", "6", "99"]);
    assert_eq!(severity.enum_values()[4].caption, "High");
    assert_eq!(severity.sibling(), Some("severity"));
    let user_type = ok("actor.user.type_id");
    assert_eq!(values(&user_type), ["0", "1", "2", "3", "4", "99"]);
    assert_eq!(user_type.container, Container::Object("user"));
    assert!(ok("time").enum_values().is_empty());
    assert!(ok("src_endpoint.ip").enum_values().is_empty());
}

#[test]
fn the_root_enums_are_the_union_over_the_classes() {
    let class_uid = ok("class_uid");
    let uids = values(&class_uid);
    assert!(uids.contains(&"3002".to_owned()) && uids.contains(&"0".to_owned()));
    assert_eq!(uids.len(), catalog().classes().len());
    let caption = class_uid
        .enum_values()
        .into_iter()
        .find(|v| v.value == "3002")
        .map(|v| v.caption.as_str());
    assert_eq!(caption, Some("Authentication"));
    let categories = values(&ok("category_uid"));
    assert_eq!(categories.len(), catalog().categories().len() + 1);
    assert!(categories.contains(&"0".to_owned()) && categories.contains(&"3".to_owned()));
    let types = values(&ok("type_uid"));
    assert!(
        types.contains(&"300201".to_owned()),
        "authentication: logon"
    );
    assert!(types.contains(&"300299".to_owned()));
    let activity = values(&ok("activity_id"));
    assert!(activity.contains(&"1".to_owned()) && activity.contains(&"7".to_owned()));
    // A class's own enum replaces nothing it should keep: status_id is 0..2 and 99.
    assert!(values(&ok("status_id")).contains(&"2".to_owned()));
    assert_eq!(
        catalog()
            .class_by_uid(3002)
            .and_then(|c| c.enums.get("type_uid"))
            .and_then(|v| v.first())
            .map(|v| v.caption.as_str()),
        Some("Authentication: Unknown")
    );
}

#[test]
fn an_enum_value_is_a_number_when_it_is_one() {
    let v = EnumValue::from(("42".to_owned(), "x".to_owned()));
    assert_eq!(v.number(), Some(42));
    assert_eq!(
        EnumValue::from(("Base".to_owned(), "x".to_owned())).number(),
        None
    );
}

#[test]
fn a_name_attribute_is_closed_only_where_the_enum_has_no_other() {
    let class_name = ok("class_name").caption_values().expect("closed");
    assert!(class_name.iter().any(|v| v.caption == "Authentication"));
    assert!(ok("category_name").caption_values().is_some());
    // `severity` and `status` take a producer's own label when the id is 99 (Other).
    assert!(ok("severity").caption_values().is_none());
    assert!(ok("status").caption_values().is_none());
    // Not a name of an id at all.
    assert!(ok("message").caption_values().is_none());
    assert!(ok("severity_id").caption_values().is_none());
}

#[test]
fn the_sibling_of_an_id_is_its_name() {
    assert_eq!(ok("class_uid").sibling(), Some("class_name"));
    assert_eq!(ok("category_uid").sibling(), Some("category_name"));
    assert_eq!(ok("type_uid").sibling(), Some("type_name"));
    assert_eq!(ok("activity_id").sibling(), Some("activity_name"));
    assert_eq!(ok("time").sibling(), None);
}

/// The screen of [`near_miss`] never rules out a candidate the alignment measure accepts: over
/// every name of the root, with each single edit of it (and a pair of them), as the segment.
#[test]
fn the_letter_screen_never_rules_out_a_near_miss() {
    let names: Vec<&str> = catalog()
        .children("")
        .iter()
        .map(|a| a.name.as_str())
        .collect();
    assert!(names.len() > 100);
    let mut checked = 0;
    for name in &names {
        let chars: Vec<char> = name.chars().collect();
        let mut variants: Vec<String> = Vec::new();
        for i in 0..chars.len() {
            // A deletion, a substitution, a swap of neighbours.
            let mut v = chars.clone();
            v.remove(i);
            variants.push(v.iter().collect());
            let mut v = chars.clone();
            v[i] = 'q';
            variants.push(v.iter().collect());
            if i + 1 < chars.len() {
                let mut v = chars.clone();
                v.swap(i, i + 1);
                variants.push(v.iter().collect());
            }
            // An insertion, and a second edit on top of the first.
            let mut v = chars.clone();
            v.insert(i, 'x');
            variants.push(v.iter().collect());
            let mut v = chars.clone();
            v.remove(i);
            if let Some(last) = v.last_mut() {
                *last = 'z';
            }
            variants.push(v.iter().collect());
        }
        for segment in &variants {
            let limit = if segment.len() >= 16 { 2 } else { 1 };
            let letters = Letters::of(&segment.to_lowercase());
            let distance = strsim::osa_distance(&name.to_lowercase(), &segment.to_lowercase());
            if distance <= limit {
                assert!(
                    letters.within(&name.to_lowercase(), limit),
                    "{segment:?} vs {name:?}: {distance} edits but screened out"
                );
                checked += 1;
            }
        }
    }
    assert!(checked > 1000, "{checked}");
    // A name that shares few letters is screened out; a non-ASCII one never is.
    let letters = Letters::of("class_uid");
    assert!(!letters.within("zzzzzzzzz", 1));
    assert!(Letters::of("clässe").within("zzzzzz", 1));
    assert!(letters.within("class_uid", 1));
    // The screen's own bound is one edit per unmatched letter.
    assert!(letters.within("class_uix", 1));
    assert!(!letters.within("class_uxx", 1));
    assert!(letters.within("class_uxx", 2));
}
