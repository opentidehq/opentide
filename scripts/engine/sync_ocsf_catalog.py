#!/usr/bin/env python3
"""Generate data/catalogs/ocsf/catalog.json from an ocsf/ocsf-schema checkout.

Reads the Open Cybersecurity Schema Framework's source files (Apache-2.0):
`categories.json`, `dictionary.json`, `events/**/*.json`, `objects/*.json` and
`profiles/*.json`, and writes the schema as the engine reads it:

- the categories (uid, name, caption);
- the dictionary's data types, reduced to their base type (`string`, `integer`,
  `long`, `float`, `boolean`, `json`);
- the dictionary's attributes: name, type (a data type or an object name),
  caption, whether it is an array, its sibling (`severity_id` -> `severity`)
  and the enum of an `*_id` attribute, as `[value, caption]` pairs;
- the event classes with a uid (`base_event` is class 0; the others'
  `class_uid` is the category's uid times 1000 plus the class's own, 3002): the names of every
  attribute the class has, its `extends` chain and the profiles of the chain
  resolved, and the enums the class (or an ancestor) defines or extends;
- the objects (the abstract ones that start with `_` aside): the same.

One release, not a union of releases: OCSF 1.x only adds. Every attribute of
every class and object, and every enum value, of each release from v1.0.0 to
1.9.0 is in 1.10 (an attribute whose object type was renamed, `kill_chain` to
`kill_chain_phase`, keeps its child names), so a path or value valid on a
pipeline that writes an earlier 1.x (Datadog's documentation links 1.4.0) is
valid here. Check it again before moving the pin across a major release.

Facts only: names, types, uids, enum values and captions. No description is
copied. Extensions (`extensions/`) are not read: they are vendor additions with
uids of their own.

Derived, as the schema server derives them: `class_uid` is the class's own uid
and caption, `category_uid` its category's, and `type_uid` is
`class_uid * 100 + activity_id`, captioned "<class>: <activity>".

Usage:
    python scripts/engine/sync_ocsf_catalog.py --schema ../ocsf-schema

The checkout must be at the commit this script pins (`PINNED_COMMIT`); `--allow-other`
regenerates from another commit, for trying a newer release before moving the pin.
The output is deterministic: running it twice writes the same bytes.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

SOURCE = "https://github.com/ocsf/ocsf-schema"
PINNED_RELEASE = "v1.10.0"
PINNED_COMMIT = "2d209039d9c476ab76e83fb58b6f99374d40a994"

# The dictionary's data types, by the base type they reduce to. A type outside
# this table is a bug in this script, never silently a string.
BASES = {
    "string_t": "string",
    "integer_t": "integer",
    "long_t": "long",
    "float_t": "float",
    "boolean_t": "boolean",
    "json_t": "json",
}


def load(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def enum_pairs(enum: dict) -> list[list[str]]:
    """An `enum` map as `[value, caption]` pairs, numeric values first, in order."""

    def key(value: str) -> tuple[int, int, str]:
        try:
            return (0, int(value), value)
        except ValueError:
            return (1, 0, value)

    return [[value, str(enum[value].get("caption", value))] for value in sorted(enum, key=key)]


def merge_enum(into: dict[str, str], enum: dict) -> None:
    """Merge `enum` into `into`; the later definition wins a value's caption."""
    for value, body in enum.items():
        into[value] = str(body.get("caption", value))


def pairs_of(merged: dict[str, str]) -> list[list[str]]:
    return enum_pairs({value: {"caption": caption} for value, caption in merged.items()})


class Schema:
    def __init__(self, root: Path) -> None:
        self.root = root
        self.dictionary = load(root / "dictionary.json")
        self.categories = load(root / "categories.json")["attributes"]
        self.profiles = {
            path.stem: load(path) for path in sorted((root / "profiles").glob("*.json"))
        }
        self.events: dict[str, dict] = {}
        for path in sorted((root / "events").rglob("*.json")):
            doc = load(path)
            # A class's category is its directory (`events/iam/`): the file does not say.
            doc.setdefault("category", path.parent.name if path.parent != root / "events" else "")
            self.events[doc["name"]] = doc
        self.objects: dict[str, dict] = {}
        for path in sorted((root / "objects").glob("*.json")):
            doc = load(path)
            self.objects[doc["name"]] = doc
        self.attributes = self.dictionary["attributes"]
        self.types = self.dictionary["types"]["attributes"]

    def base_of(self, type_name: str) -> str | None:
        """The base type a data type reduces to, or None for an object name."""
        seen = set()
        while type_name in self.types:
            if type_name in BASES:
                return BASES[type_name]
            if type_name in seen:
                break
            seen.add(type_name)
            type_name = self.types[type_name]["type"]
        return None

    def chain(self, table: dict[str, dict], name: str, root: str | None) -> list[dict]:
        """The document and its ancestors, the root of the chain first."""
        out = []
        seen = set()
        while name in table and name not in seen:
            seen.add(name)
            out.append(table[name])
            name = table[name].get("extends", "")
        if root is not None and root not in seen:
            raise SystemExit(f"{root} is not in the chain")
        out.reverse()
        return out

    def resolve(
        self, table: dict[str, dict], name: str
    ) -> tuple[list[str], dict[str, dict[str, str]]]:
        """The attribute names and the enums of a class or object, by walking `extends`."""
        names: set[str] = set()
        enums: dict[str, dict[str, str]] = {}
        profiles: list[str] = []
        for doc in self.chain(table, name, None):
            profiles.extend(doc.get("profiles", []))
            for attr, body in doc["attributes"].items():
                if attr == "$include":
                    for include in body:
                        profiles.append(Path(include).stem)
                    continue
                names.add(attr)
                if "enum" in body:
                    merge_enum(enums.setdefault(attr, {}), body["enum"])
        for profile in profiles:
            if profile not in self.profiles:
                raise SystemExit(f"{name}: unknown profile {profile}")
            for attr, body in self.profiles[profile]["attributes"].items():
                names.add(attr)
                if "enum" in body:
                    merge_enum(enums.setdefault(attr, {}), body["enum"])
        for attr in names:
            if attr not in self.attributes:
                raise SystemExit(f"{name}: attribute {attr} is not in the dictionary")
        # The dictionary's own enum is the base the container's extends.
        for attr in list(enums):
            base = self.attributes[attr].get("enum")
            if base:
                merged: dict[str, str] = {}
                merge_enum(merged, base)
                merged.update(enums[attr])
                enums[attr] = merged
        return sorted(names), enums


def build(schema: Schema, commit: str, version: str) -> dict:
    # Types: every data type with its base.
    types = []
    for name in sorted(schema.types):
        base = schema.base_of(name)
        if base is None:
            raise SystemExit(f"data type {name} has no known base")
        types.append({"name": name, "base": base})

    siblings: dict[str, str] = {}
    for table in (schema.events, schema.objects):
        for doc in table.values():
            for attr, body in doc["attributes"].items():
                if attr != "$include" and "sibling" in body:
                    siblings.setdefault(attr, body["sibling"])

    categories = []
    for name, body in sorted(schema.categories.items(), key=lambda kv: kv[1]["uid"]):
        categories.append({"uid": body["uid"], "name": name, "caption": body["caption"]})
    category_by_name = {c["name"]: c for c in categories}

    classes = []
    for name, doc in sorted(schema.events.items()):
        if name != "base_event" and doc.get("uid") is None:
            continue  # a category's base class (`iam`): no uid, never an event
        names, enums = schema.resolve(schema.events, name)
        category = doc.get("category", "")
        # The `class_uid` is the category's uid times 1000 plus the class's own: 3002.
        uid = 0 if name == "base_event" else category_by_name[category]["uid"] * 1000 + doc["uid"]
        caption = doc["caption"]
        enums["class_uid"] = {str(uid): caption}
        if category in category_by_name:
            enums["category_uid"] = {
                str(category_by_name[category]["uid"]): category_by_name[category]["caption"]
            }
        elif name == "base_event":
            enums["category_uid"] = {"0": "Uncategorized"}
        if "activity_id" in enums:
            enums["type_uid"] = {
                str(uid * 100 + int(value)): f"{caption}: {activity}"
                for value, activity in enums["activity_id"].items()
                if value.isdigit()
            }
        classes.append(
            {
                "uid": uid,
                "name": name,
                "caption": caption,
                "category": category,
                "attributes": names,
                "enums": {attr: pairs_of(values) for attr, values in sorted(enums.items())},
            }
        )
    classes.sort(key=lambda c: c["uid"])

    objects = []
    for name, doc in sorted(schema.objects.items()):
        if name.startswith("_") or name == "object":
            continue
        names, enums = schema.resolve(schema.objects, name)
        objects.append(
            {
                "name": name,
                "caption": doc["caption"],
                "attributes": names,
                "enums": {attr: pairs_of(values) for attr, values in sorted(enums.items())},
            }
        )

    object_names = {o["name"] for o in objects} | {"object"}
    attributes = []
    for name in sorted(schema.attributes):
        body = schema.attributes[name]
        type_name = body["type"]
        if schema.base_of(type_name) is None and type_name not in object_names | set(
            schema.objects
        ):
            raise SystemExit(
                f"attribute {name}: type {type_name} is neither a data type nor an object"
            )
        row: dict = {"name": name, "type": type_name, "caption": body.get("caption", name)}
        if body.get("is_array"):
            row["array"] = True
        sibling = body.get("sibling") or siblings.get(name)
        if sibling:
            row["sibling"] = sibling
        if "enum" in body:
            merged: dict[str, str] = {}
            merge_enum(merged, body["enum"])
            row["enum"] = pairs_of(merged)
        attributes.append(row)
    by_name = {a["name"]: a for a in attributes}
    # The names the schema server derives from an id, where the dictionary does not say so.
    for ident, label in (
        ("class_uid", "class_name"),
        ("category_uid", "category_name"),
        ("type_uid", "type_name"),
    ):
        by_name[ident].setdefault("sibling", label)

    return {
        "source": SOURCE,
        "release": PINNED_RELEASE,
        "version": version,
        "commit": commit,
        "categories": categories,
        "types": types,
        "attributes": attributes,
        "classes": classes,
        "objects": objects,
    }


def dump(catalog: dict) -> str:
    """One row per line, keys in a fixed order: a diff reads as the schema's."""

    def row(value: object) -> str:
        return json.dumps(value, ensure_ascii=False, separators=(",", ":"))

    head = {k: catalog[k] for k in ("source", "release", "version", "commit")}
    lines = ["{"]
    parts = [f"{json.dumps(k)}:{json.dumps(v)}" for k, v in head.items()]
    for section in ("categories", "types", "attributes", "classes", "objects"):
        rows = ",\n".join(row(r) for r in catalog[section])
        parts.append(f'"{section}":[\n{rows}\n]')
    lines.append(",\n".join(parts))
    lines.append("}")
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--schema", type=Path, required=True, help="an ocsf/ocsf-schema checkout")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "data/catalogs/ocsf",
    )
    parser.add_argument(
        "--allow-other", action="store_true", help="accept a commit other than the pin"
    )
    args = parser.parse_args()
    root = args.schema.resolve()
    commit = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True, check=True
    ).stdout.strip()
    if commit != PINNED_COMMIT and not args.allow_other:
        sys.exit(f"{root} is at {commit}, the pin is {PINNED_COMMIT} ({PINNED_RELEASE})")
    version = load(root / "version.json")["version"]
    catalog = build(Schema(root), commit, version)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "catalog.json").write_text(dump(catalog), encoding="utf-8", newline="\n")
    print(
        f"wrote {args.out / 'catalog.json'}: {len(catalog['classes'])} classes, "
        f"{len(catalog['objects'])} objects, {len(catalog['attributes'])} attributes"
    )


if __name__ == "__main__":
    main()
