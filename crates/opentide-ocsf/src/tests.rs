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

fn ext_names(extensions: &[Extension]) -> Vec<(u32, &str, &str, &str)> {
    extensions
        .iter()
        .map(|e| {
            (
                e.uid,
                e.name.as_str(),
                e.caption.as_str(),
                e.version.as_str(),
            )
        })
        .collect()
}

#[test]
fn the_platform_extensions_are_listed_by_uid() {
    assert_eq!(
        ext_names(extensions()),
        [
            (1, "linux", "Linux", "1.10.0"),
            (2, "win", "Windows", "1.10.0"),
            (3, "macos", "macOS", "1.10.0"),
        ]
    );
    assert!(std::ptr::eq(extensions(), catalog().extensions()));
    assert_eq!(extension("win").map(|e| e.uid), Some(2));
    assert_eq!(
        extension("macos").map(|e| e.caption.as_str()),
        Some("macOS")
    );
    assert!(extension("Win").is_none(), "names are exact");
    assert!(extension("windows").is_none(), "the name is `win`");
    assert_eq!(extension_by_uid(1).map(|e| e.name.as_str()), Some("linux"));
    assert_eq!(extension_by_uid(3).map(|e| e.name.as_str()), Some("macos"));
    assert!(extension_by_uid(0).is_none());
    assert!(
        extension_by_uid(4).is_none(),
        "a vendor's extension is not held"
    );
}

#[test]
fn an_extension_class_has_the_uid_the_schema_server_derives() {
    // extension uid * 100000 + category uid * 1000 + the class's own uid.
    let expected = [
        (201_001, "registry_key_activity", "system"),
        (201_002, "registry_value_activity", "system"),
        (201_003, "windows_resource_activity", "system"),
        (201_004, "windows_service_activity", "system"),
        (205_004, "registry_key_query", "discovery"),
        (205_005, "registry_value_query", "discovery"),
        (205_019, "prefetch_query", "discovery"),
    ];
    for (uid, name, category) in expected {
        let class = class_by_uid(uid).unwrap_or_else(|| panic!("{uid}"));
        assert_eq!(class.name, name);
        assert_eq!(class.category, category, "{name}");
        assert_eq!(class.extension.as_deref(), Some("win"), "{name}");
        assert_eq!(class_by_name(name).map(|c| c.uid), Some(uid));
    }
    let with_extension: Vec<u32> = catalog()
        .classes()
        .iter()
        .filter(|c| c.extension.is_some())
        .map(|c| c.uid)
        .collect();
    assert_eq!(
        with_extension.len(),
        expected.len(),
        "Linux and macOS define no class"
    );
    assert!(with_extension.windows(2).all(|w| w[0] < w[1]));
    assert_eq!(catalog().classes().len(), 88);
    assert_eq!(catalog().classes().last().map(|c| c.uid), Some(205_019));
    assert!(class_by_uid(201_099).is_none());
    assert!(class_by_uid(101_001).is_none(), "Linux defines no class");
    // A core class has no extension.
    assert_eq!(
        class_by_uid(3002).and_then(|c| c.extension.as_deref()),
        None
    );
    assert_eq!(class_by_uid(0).and_then(|c| c.extension.as_deref()), None);
    assert_eq!(
        class_by_uid(1001).and_then(|c| c.extension.as_deref()),
        None
    );
}

#[test]
fn an_extension_class_is_in_its_core_category() {
    let key = class_by_uid(201_001).expect("201001");
    assert_eq!(key.caption, "Registry Key Activity");
    assert_eq!(category_by_uid(1).map(|c| c.name.as_str()), Some("system"));
    let enum_of = |class: &Class, name: &str| -> Vec<(String, String)> {
        class.enums[name]
            .iter()
            .map(|v| (v.value.clone(), v.caption.clone()))
            .collect()
    };
    assert_eq!(
        enum_of(key, "class_uid"),
        [("201001".to_owned(), "Registry Key Activity".to_owned())]
    );
    assert_eq!(
        enum_of(key, "category_uid"),
        [("1".to_owned(), "System Activity".to_owned())]
    );
    let types = enum_of(key, "type_uid");
    assert_eq!(types.len(), 11, "unknown, nine activities and other");
    assert_eq!(
        types[0],
        (
            "20100100".to_owned(),
            "Registry Key Activity: Unknown".to_owned()
        )
    );
    assert_eq!(
        types[1],
        (
            "20100101".to_owned(),
            "Registry Key Activity: Create".to_owned()
        )
    );
    assert_eq!(
        types[9],
        (
            "20100109".to_owned(),
            "Registry Key Activity: Export".to_owned()
        )
    );
    assert_eq!(
        types[10],
        (
            "20100199".to_owned(),
            "Registry Key Activity: Other".to_owned()
        )
    );
    let prefetch = class_by_uid(205_019).expect("205019");
    assert_eq!(prefetch.caption, "Prefetch Query");
    assert_eq!(
        enum_of(prefetch, "category_uid"),
        [("5".to_owned(), "Discovery".to_owned())]
    );
    assert_eq!(
        enum_of(prefetch, "type_uid")[1],
        ("20501901".to_owned(), "Prefetch Query: Query".to_owned())
    );
    // Its attributes: its own, its base class's and the object's.
    for name in [
        "access_mask",
        "reg_key",
        "prev_reg_key",
        "create_mask",
        "open_mask",
    ] {
        assert!(key.attributes.iter().any(|a| a == name), "{name}");
    }
    for name in ["actor", "severity_id", "time"] {
        assert!(key.attributes.iter().any(|a| a == name), "{name} (extends)");
    }
    assert!(prefetch.attributes.iter().any(|a| a == "run_count"));
    assert!(!prefetch.attributes.iter().any(|a| a == "reg_key"));
}

#[test]
fn the_extension_ids_are_in_the_root_enums() {
    let classes = values(&ok("class_uid"));
    for uid in [
        "201001", "201002", "201003", "201004", "205004", "205005", "205019",
    ] {
        assert!(classes.contains(&uid.to_owned()), "{uid}");
    }
    assert!(!classes.contains(&"201099".to_owned()));
    assert_eq!(classes.len(), catalog().classes().len());
    let types = values(&ok("type_uid"));
    assert!(types.contains(&"20100101".to_owned()));
    assert!(
        types.contains(&"20100403".to_owned()),
        "windows_service_activity: 3"
    );
    assert!(!types.contains(&"20100110".to_owned()));
    let caption = ok("class_name").caption_values().expect("closed");
    assert!(caption.iter().any(|v| v.caption == "Registry Value Query"));
}

#[test]
fn an_extension_object_and_attribute_carry_their_extension() {
    let key = object("reg_key").expect("reg_key");
    assert_eq!(key.extension.as_deref(), Some("win"));
    assert_eq!(key.caption, "Registry Key");
    assert_eq!(
        key.attributes,
        ["is_system", "modified_time", "path", "security_descriptor"]
    );
    assert_eq!(
        object("reg_value").and_then(|o| o.extension.as_deref()),
        Some("win")
    );
    assert_eq!(
        object("win_resource").and_then(|o| o.extension.as_deref()),
        Some("win")
    );
    assert_eq!(
        object("win_service").and_then(|o| o.extension.as_deref()),
        Some("win")
    );
    let named: Vec<&str> = catalog()
        .objects()
        .iter()
        .filter(|o| o.extension.is_some())
        .map(|o| o.name.as_str())
        .collect();
    assert_eq!(
        named,
        ["reg_key", "reg_value", "win_resource", "win_service"]
    );
    // A core object an extension patches is still core.
    assert_eq!(object("process").and_then(|o| o.extension.as_deref()), None);
    assert_eq!(
        object("evidences").and_then(|o| o.extension.as_deref()),
        None
    );
    let attribute = |name: &str| catalog().attribute(name).expect(name);
    assert_eq!(attribute("reg_key").extension.as_deref(), Some("win"));
    assert_eq!(
        attribute("token_elevation_type_id").extension.as_deref(),
        Some("win")
    );
    assert_eq!(attribute("process").extension, None);
    // An attribute the Linux and macOS profiles add is a core one.
    assert_eq!(attribute("euid").extension, None);
    assert_eq!(attribute("auid").extension, None);
    let count = catalog()
        .attributes()
        .iter()
        .filter(|a| a.extension.is_some())
        .count();
    assert_eq!(count, 29);
    assert_eq!(catalog().attributes().len(), 1079);
    assert_eq!(catalog().objects().len(), 200);
    // The extension's data type reduces to a string.
    assert_eq!(
        catalog().base_by_type.get("reg_key_path_t"),
        Some(&ValueKind::String)
    );
}

#[test]
fn an_extension_object_resolves_like_a_core_one() {
    let path = ok("reg_key.path");
    assert_eq!(path.kind, ValueKind::String);
    assert_eq!(path.container, Container::Object("reg_key"));
    assert!(!path.free_form);
    let key = ok("reg_key");
    assert_eq!(key.kind, ValueKind::Object("reg_key"));
    assert_eq!(key.container, Container::Root);
    assert_eq!(key.type_label(), "object (reg_key)");
    assert_eq!(
        ok("prev_reg_key.path").container,
        Container::Object("reg_key")
    );
    assert_eq!(ok("reg_value.reg_integer_data").kind, ValueKind::Long);
    assert_eq!(
        ok("process.hosted_services").type_label(),
        "object (win_service)[]"
    );
    // The type is an enum of the object.
    let kind = ok("reg_value.type_id");
    assert_eq!(kind.container, Container::Object("reg_value"));
    assert_eq!(values(&kind)[0], "0");
    assert!(values(&kind).len() > 3);
    // The Windows service takes the attributes of the core `service` it extends.
    let service = object("win_service").expect("win_service");
    for name in [
        "name",
        "uid",
        "labels",
        "version",
        "cmd_line",
        "service_type_id",
    ] {
        assert!(service.attributes.iter().any(|a| a == name), "{name}");
    }
    assert_eq!(
        ok("win_service.service_start_type_id").sibling(),
        Some("service_start_type")
    );
    assert_eq!(
        values(&ok("win_service.service_start_type_id")),
        ["0", "1", "2", "3", "4", "5", "99"]
    );
    assert_eq!(
        ok("win_service.name").container,
        Container::Object("win_service")
    );
    assert_eq!(
        ok("win_service.hosting_process.pid").kind,
        ValueKind::Integer
    );
    assert_eq!(
        ok("win_service.service_dll_file.name").kind,
        ValueKind::String
    );
    // A core object that now holds an extension's: evidences, query evidence, startup item.
    assert_eq!(
        ok("evidences.reg_key.path").container,
        Container::Object("reg_key")
    );
    assert_eq!(ok("evidences.win_service.name").kind, ValueKind::String);
    assert!(resolve("evidences.reg_value.name").is_ok());
    assert!(resolve("query_evidence.reg_key.path").is_ok());
    assert!(resolve("startup_item.win_service.name").is_ok());
    assert!(
        resolve("evidences.win_resource").is_err(),
        "not given to evidences"
    );
}

#[test]
fn a_patch_adds_to_its_core_object_and_what_extends_it() {
    let token = ok("process.token_elevation_type_id");
    assert_eq!(token.kind, ValueKind::Integer);
    assert_eq!(token.container, Container::Object("process"));
    assert_eq!(values(&token), ["0", "1", "2", "3", "99"]);
    assert_eq!(token.enum_values()[2].caption, "Full");
    assert_eq!(token.sibling(), Some("token_elevation_type"));
    assert_eq!(
        ok("actor.process.token_elevation_type").kind,
        ValueKind::String
    );
    assert_eq!(
        ok("process.hosted_services.service_type").kind,
        ValueKind::String
    );
    // The Linux and macOS profiles.
    for path in [
        "process.auid",
        "process.egid",
        "process.euid",
        "process.group",
        "actor.process.euid",
        "actor.process.group.name",
        "evidences.process.auid",
    ] {
        assert!(resolve(path).is_ok(), "{path}");
    }
    assert_eq!(ok("actor.process.euid").kind, ValueKind::Integer);
    assert_eq!(
        ok("actor.process.euid").container,
        Container::Object("process")
    );
    let process = object("process").expect("process");
    for name in [
        "auid",
        "egid",
        "euid",
        "group",
        "hosted_services",
        "token_elevation_type",
    ] {
        assert!(process.attributes.iter().any(|a| a == name), "{name}");
    }
    assert!(
        process.attributes.iter().any(|a| a == "pid"),
        "its own are kept"
    );
    assert!(process.attributes.windows(2).all(|w| w[0] < w[1]));
    // What the patch did not touch.
    assert!(resolve("user.euid").is_err());
    assert!(resolve("file.token_elevation_type").is_err());
    assert!(resolve("process.reg_key").is_err());
}

#[test]
fn an_extension_attribute_has_a_near_miss() {
    let err = resolve("process.token_elevation_typ").expect_err("typo");
    assert_eq!(err.segment_index, 1);
    assert_eq!(err.parent, Some("process"));
    assert_eq!(
        err.suggestion.as_deref(),
        Some("process.token_elevation_type")
    );
    let err = resolve("reg_key.pathh").expect_err("typo");
    assert_eq!(err.parent, Some("reg_key"));
    assert_eq!(err.suggestion.as_deref(), Some("reg_key.path"));
    let err = resolve("reg_kye").expect_err("typo");
    assert_eq!(err.suggestion.as_deref(), Some("reg_key"));
    let err = resolve("process.euidd").expect_err("typo");
    assert_eq!(err.suggestion.as_deref(), Some("process.euid"));
    // A class that does not take it: the root accepts every class's attribute.
    assert!(resolve("access_mask").is_ok());
}

#[test]
fn the_root_and_its_children_hold_the_extension_attributes() {
    let root = catalog().root_attributes();
    for name in [
        "reg_key",
        "reg_value",
        "win_service",
        "win_resource",
        "prev_reg_key",
        "run_count",
    ] {
        assert!(root.iter().any(|a| a == name), "{name}");
    }
    let names =
        |path: &str| -> Vec<&str> { children(path).iter().map(|a| a.name.as_str()).collect() };
    assert_eq!(
        names("reg_key"),
        ["is_system", "modified_time", "path", "security_descriptor"]
    );
    assert!(names("process").contains(&"euid"));
    assert!(names("evidences").contains(&"reg_key"));
    assert!(!names("evidences").contains(&"win_resource"));
}

/// A type named after its kind (`string_t` for a string) adds nothing to the label.
#[test]
fn a_type_named_after_its_kind_is_left_out_of_the_label() {
    assert_eq!(ok("message").type_label(), "string");
    assert_eq!(ok("activity_id").type_label(), "integer");
    assert_eq!(ok("dst_endpoint.port").type_label(), "integer (port_t)");
}

/// Each letter of the name matches one letter of the candidate: a letter used up is gone.
#[test]
fn a_letter_of_the_name_matches_once() {
    let letters = Letters::of("ab");
    assert!(letters.within("ab", 0));
    assert!(!letters.within("aab", 0));
    assert!(letters.within("aab", 1));
    assert!(!letters.within("aaab", 1));
}

#[test]
fn twelve_values_are_listed_and_thirteen_are_counted() {
    let values: Vec<_> = (1..=13)
        .map(|n| EnumValue::from((n.to_string(), String::new())))
        .collect();
    let values: Vec<_> = values.iter().collect();
    assert_eq!(
        listed(&values[..12]),
        "1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12"
    );
    assert_eq!(listed(&values), "13 values");
}

/// The extension's uid is the number over 100000 (a class) or 10000000 (a type): one the catalog
/// holds (1 to 3) and a core value (0) can be checked, any other cannot.
#[test]
fn an_unheld_extension_uid_is_told_at_its_boundary() {
    for (name, number, unheld) in [
        ("class_uid", 0, false),
        ("class_uid", 9_999, false),
        ("class_uid", 99_999, false),
        ("class_uid", 100_000, false),
        ("class_uid", 201_001, false),
        ("class_uid", 201_099, false),
        ("class_uid", 399_999, false),
        ("class_uid", 400_000, true),
        ("class_uid", 99_602_001, true),
        ("class_uid", -400_000, false),
        ("type_uid", 300_201, false),
        ("type_uid", 9_999_999, false),
        ("type_uid", 10_000_000, false),
        ("type_uid", 39_999_999, false),
        ("type_uid", 40_000_000, true),
        ("type_uid", 9_960_200_101, true),
        ("category_uid", 8, false),
        ("category_uid", 29, false),
        ("category_uid", 30, true),
        ("category_uid", 200, true),
        // Another enum's number is no extension's by its size.
        ("severity_id", 400_000, false),
        ("activity_id", 40_000_000, false),
    ] {
        assert_eq!(
            is_unheld_extension_uid(name, number),
            unheld,
            "{name} {number}"
        );
    }
}

#[test]
fn the_captions_keep_what_each_class_calls_a_number() {
    let numbers = |path: &str, caption: &str| -> Vec<i64> {
        ok(path)
            .captions()
            .iter()
            .filter(|v| v.caption == caption)
            .filter_map(|v| v.number())
            .collect()
    };
    let captions = |path: &str, number: i64| -> Vec<&str> {
        ok(path)
            .captions()
            .iter()
            .filter(|v| v.number() == Some(number))
            .map(|v| v.caption.as_str())
            .collect()
    };
    // One number has several captions over the classes, and one caption several numbers.
    assert!(captions("activity_id", 1).contains(&"Create"));
    assert!(captions("activity_id", 1).contains(&"Logon"));
    assert_eq!(numbers("activity_id", "Logon"), [1]);
    assert_eq!(numbers("activity_id", "Create"), [1, 6]);
    // The dictionary's enum, and an object's own, whose captions the classes do not touch.
    assert_eq!(numbers("severity_id", "High"), [4]);
    assert_eq!(captions("severity_id", 4), ["High"]);
    assert_eq!(
        ok("actor.user.type_id").captions(),
        ok("actor.user.type_id").enum_values()
    );
    // By number, each pair once, and every value of the enum.
    for path in ["severity_id", "activity_id", "class_uid", "type_uid"] {
        let all = ok(path).captions();
        assert!(
            all.windows(2).all(|w| w[0].number() <= w[1].number()),
            "{path}"
        );
        for (i, value) in all.iter().enumerate() {
            assert!(!all[i + 1..].contains(value), "{path} {value:?}");
        }
        assert!(ok(path).enum_values().iter().all(|v| all.contains(v)));
    }
    // No enum, no caption.
    assert!(ok("message").captions().is_empty());
    assert!(ok("unmapped.activity_id").captions().is_empty());
}
