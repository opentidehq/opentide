"""The Tide models as Python sees them (UC-1.9, #815; ADR 0011, ADR 0018): the classes of
`opentide._native.models`: names, identifiers, validation and its errors, dumps, aliases,
frozen, equality, hashing, pickling and copies.

These ran in an embedded CPython from the model crate's tests until the binding left that
crate (#2498); the assertions are the same. The comparison with the retired Pydantic models
on every corpus is in `tests/test_package/test_public_api.py` and the Rust tests of
`opentide-schema` (`tests/oracle/`).
"""

# ruff: noqa: B018, E501
from __future__ import annotations

import datetime

import opentide._native.models as m

RULE = {
    "name": "Rule",
    "metadata": {
        "uuid": "00000000-0000-4000-8000-000000000001",
        "schema": "rule::1.1",
        "version": 1,
        "created": datetime.date(2026, 1, 1),
        "modified": "2026-01-02",
        "tlp": "clear",
        "reviewed": datetime.datetime(2026, 1, 3, 10, 0, tzinfo=datetime.UTC),
    },
    "description": "d",
    "platforms": {"b": {"z": 1, "a": [1.5, None, True]}, "a": {}},
    "configurations": {
        "sentinel": {
            "status": "STAGING",
            "query": "T | take 1",
            "scheduling": {"frequency": "PT1H", "lookback": "PT2H"},
            "alert": {"severity": "High"},
        }
    },
}


def fails(cls, value):
    try:
        cls.model_validate(value)
    except m.ValidationError as error:
        return error
    raise AssertionError(f"{value!r} was accepted")


def errors_at(error, loc):
    return [(e["type"], e["msg"]) for e in error.errors() if e["loc"] == loc]


def test_the_classes_have_their_pydantic_names_and_identifiers():
    assert m.__name__ == "opentide._native.models", m.__name__
    for name, identifier in (
        ("DetectionRule", "rule::1.0"),
        ("DetectionRule_v1_1", "rule::1.1"),
        ("DetectionObjective", "objective::1.0"),
        ("DetectionObjective_v1_1", "objective::1.1"),
        ("ThreatVector", "threat::1.0"),
        ("ThreatVector_v1_1", "threat::1.1"),
        ("SentinelConfig", "platform::sentinel::1.0"),
        ("SysdigConfig", "platform::sysdig::1.1"),
    ):
        cls = getattr(m, name)
        assert cls.__name__ == name and cls.__module__ == "opentide._native.models"
        assert cls.__schema_identifier__ == identifier and cls.schema_identifier() == identifier
    assert not hasattr(m.ObjectMetadata, "__schema_identifier__")
    assert m.ObjectMetadata.__tide_fields__[1] == ("schema_id", "schema")
    assert issubclass(m.ValidationError, ValueError)


def test_a_rule_validates_reads_dumps_and_is_frozen():
    rule = m.DetectionRule_v1_1.model_validate(RULE)
    assert type(rule) is m.DetectionRule_v1_1
    # Dates as the loader writes them; a UTC offset as Z.
    assert rule.metadata.created == "2026-01-01"
    assert rule.metadata.reviewed == "2026-01-03T10:00:00Z", rule.metadata.reviewed
    # The serialised name reads the attribute.
    assert rule.metadata.schema == rule.metadata.schema_id == "rule::1.1"
    try:
        rule.metadata.nothing
    except AttributeError as error:
        assert "nothing" in str(error)
    else:
        raise AssertionError("an unknown attribute was read")
    # Free-form mappings keep the document's order, as a dict does.
    assert list(rule.platforms) == ["b", "a"] and list(rule.platforms["b"]) == ["z", "a"]
    assert rule.platforms["b"]["a"] == [1.5, None, True]
    sentinel = rule.configurations.sentinel
    assert type(sentinel) is m.SentinelConfig and sentinel.scheduling.frequency == "PT1H"
    assert rule.platform_statuses == {"sentinel": "STAGING"}
    assert rule.alert_severity == "Informational" and rule.displayed_severity is None
    assert rule.platform_configs() == rule.configurations
    bare = m.DetectionRule_v1_1.model_validate(dict(RULE, configurations=None, severity="High"))
    assert bare.platform_statuses == {} and bare.displayed_severity == "High"
    try:
        bare.platform_configs()
    except ValueError as error:
        assert (
            str(error)
            == "Rule 00000000-0000-4000-8000-000000000001 (Rule) has no configurations block"
        )
    else:
        raise AssertionError("a rule without configurations gave some")

    dumped = rule.model_dump()
    assert dumped["metadata"]["schema_id"] == "rule::1.1" and "schema" not in dumped["metadata"]
    assert (
        dumped["severity"] is None
        and dumped["configurations"]["sentinel"]["platform_schema"] is None
    )
    by_alias = rule.model_dump(by_alias=True, exclude_none=True)
    assert by_alias["metadata"]["schema"] == "rule::1.1" and "severity" not in by_alias
    assert "schema" not in by_alias["configurations"]["sentinel"]
    assert m.DetectionRule_v1_1.model_validate(by_alias) == rule
    assert m.DetectionRule_v1_1.model_validate_json(rule.model_dump_json(by_alias=True)) == rule
    assert m.DetectionRule_v1_1.model_validate(rule) is not rule
    assert sentinel.schema is None and sentinel.platform_schema is None
    assert (
        m.SentinelConfig.model_validate(
            dict(RULE["configurations"]["sentinel"], schema="platform::sentinel::1.0")
        ).schema
        == "platform::sentinel::1.0"
    )

    for target, name in ((rule, "name"), (rule.metadata, "uuid"), (sentinel, "query")):
        try:
            setattr(target, name, "changed")
        except AttributeError:
            pass
        else:
            raise AssertionError(f"{type(target).__name__}.{name} is writable")


def test_equality_hashing_repr_pickling_and_copies_go_by_value():
    import copy
    import pickle

    rule = m.DetectionRule_v1_1.model_validate(RULE)
    twin = m.DetectionRule_v1_1.model_validate(RULE)
    assert twin is not rule and twin == rule and hash(twin) == hash(rule) and len({rule, twin}) == 1
    reordered = dict(RULE, platforms={"a": {}, "b": {"a": [1.5, None, True], "z": 1}})
    other = m.DetectionRule_v1_1.model_validate(reordered)
    assert other == rule and hash(other) == hash(rule)
    renamed = rule.model_copy(update={"name": "Other"})
    assert renamed.name == "Other" and renamed != rule and rule.name == "Rule"
    assert rule.model_copy() == rule and copy.deepcopy(rule) == rule
    assert pickle.loads(pickle.dumps(rule)) == rule
    assert repr(rule).startswith(
        "DetectionRule_v1_1(name='Rule', metadata=RuleMetadata(uuid='00000000-0000-4000-8000-000000000001', schema_id='rule::1.1', version=1,"
    ), repr(rule)
    try:
        rule.model_copy(update={"name": 3})
    except m.ValidationError as error:
        assert error.errors() == [
            {"type": "string_type", "loc": ("name",), "msg": "Input should be a valid string"}
        ]
    else:
        raise AssertionError("an invalid copy was made")
    schema = m.DetectionRule_v1_1.model_json_schema()
    assert "metadata" in schema["properties"] and "name" in schema["required"]


def test_validation_reports_every_error_as_pydantic_does():
    try:
        m.DetectionRule.model_validate({"name": 1, "metadata": {"schema": "rule::1.0"}, "extra": 2})
    except m.ValidationError as error:
        errors = error.errors()
        assert error.title == "DetectionRule" and error.error_count() == len(errors)
        kinds = [(e["type"], e["loc"]) for e in errors]
        assert ("string_type", ("name",)) in kinds, kinds
        assert ("missing", ("metadata", "uuid")) in kinds, kinds
        assert ("missing", ("description",)) in kinds, kinds
        assert ("extra_forbidden", ("extra",)) in kinds, kinds
        # A fresh list each time: changing one changes nothing.
        errors.clear()
        assert error.errors()
        assert len(str(error).splitlines()) == error.error_count(), str(error)
        assert "name: Input should be a valid string" in str(error).splitlines(), str(error)
    else:
        raise AssertionError("an invalid rule was accepted")


def test_a_value_no_document_holds_is_a_validation_error_at_its_location():
    INT = ("int_parsing_size", "Input should be an integer from -2**63 to 2**63 - 1")
    # An int past 64 bits, in a `str` field: the recorded error replaces the
    # conversion's, and every other error is still reported.
    error = fails(m.DetectionRule_v1_1, dict(RULE, name=2**70, description=None))
    assert errors_at(error, ("name",)) == [INT], error.errors()
    assert errors_at(error, ("description",)) == [
        ("string_type", "Input should be a valid string")
    ], error.errors()
    # In an optional field, which reads the stand-in `None` without an error.
    error = fails(m.DetectionRule_v1_1, dict(RULE, severity=-(2**63) - 1))
    assert [(e["type"], e["loc"]) for e in error.errors()] == [("int_parsing_size", ("severity",))]
    assert error.error_count() == 1
    # The bounds themselves are 64-bit integers.
    for edge in (2**63 - 1, -(2**63)):
        rule = m.DetectionRule_v1_1.model_validate(dict(RULE, platforms={"x": {"v": edge}}))
        assert rule.platforms == {"x": {"v": edge}}
    # A type no document holds, under a key and in a list.
    TYPE = "Input should be None, a bool, int, float, str, date, time, list, tuple, dict or model, not "
    error = fails(
        m.DetectionRule_v1_1, dict(RULE, platforms={"x": {"v": [1, object()]}}, name={1, 2})
    )
    assert errors_at(error, ("platforms", "x", "v", 1)) == [("is_instance_of", TYPE + "object")], (
        error.errors()
    )
    assert errors_at(error, ("name",)) == [("is_instance_of", TYPE + "set")], error.errors()
    # A key no document holds is refused where the conversion names the entry it
    # reads as `None` (`null`); the mapping's other errors are still reported.
    metadata = {key: value for key, value in RULE["metadata"].items() if key != "uuid"}
    error = fails(m.DetectionRule_v1_1, dict(RULE, metadata={**metadata, object(): 1}))
    assert [(e["type"], e["loc"]) for e in error.errors()] == [
        ("missing", ("metadata", "uuid")),
        ("is_instance_of", ("metadata", "null")),
    ], error.errors()
    # A key that is a collection (a tuple, a hashable model) is refused as a
    # key that is not a string, on a model and in a free-form field alike,
    # never kept as its text (#1595).
    KEY = ("invalid_key", "Keys should be strings")
    for value, loc in (
        (dict(RULE, platforms={"x": {(1, 2): "v"}}), ("platforms", "x", "[...]")),
        (dict(RULE, metadata={**RULE["metadata"], (1, 2): 1}), ("metadata", "[...]")),
        # Inside a free-form value, which takes any key that is a string.
        (dict(RULE, platforms={"x": {"v": {(1, 2): "q"}}}), ("platforms", "x", "v", "[...]")),
    ):
        error = fails(m.DetectionRule_v1_1, value)
        assert [(e["type"], e["msg"]) for e in error.errors()] == [KEY], error.errors()
        assert error.errors()[0]["loc"] == loc, error.errors()
    error = fails(m.DetectionRule, object())
    assert [(e["type"], e["loc"], e["msg"]) for e in error.errors()] == [
        ("is_instance_of", (), TYPE + "object")
    ]
    assert str(error) == TYPE + "object", str(error)
    # A str with a lone surrogate is not text.
    error = fails(m.DetectionRule_v1_1, dict(RULE, name="\ud800"))
    assert errors_at(error, ("name",)) == [
        (
            "string_unicode",
            "Input should be a valid string, unable to parse raw data as a unicode string",
        )
    ]
    # A value nested past the limit (a list that holds itself too).
    nested = []
    deep = nested
    for _ in range(600):
        deep.append([])
        deep = deep[0]
    error = fails(m.DetectionRule_v1_1, dict(RULE, platforms={"x": {"v": nested}}))
    assert [e["type"] for e in error.errors()] == ["recursion_loop"], error.errors()
    assert error.errors()[0]["loc"][:4] == ("platforms", "x", "v", 0)
    assert "nest at most" in str(error)
    cycle = []
    cycle.append(cycle)
    error = fails(m.DetectionRule_v1_1, dict(RULE, platforms={"x": {"v": cycle}}))
    assert [e["type"] for e in error.errors()] == ["recursion_loop"], error.errors()


def test_errors_carry_the_input_and_the_context_they_record():
    REVIEWED = "metadata.reviewed must be an ISO 8601 date (YYYY-MM-DD) or datetime"
    metadata = dict(RULE["metadata"], reviewed="yesterday")
    error = fails(m.DetectionRule_v1_1, dict(RULE, metadata=metadata))
    assert error.errors() == [
        {
            "type": "value_error",
            "loc": ("metadata", "reviewed"),
            "msg": REVIEWED,
            "input": "yesterday",
            "ctx": {"error": REVIEWED},
        }
    ], error.errors()
    # Not a string: no input; a model's type error names its class.
    error = fails(m.DetectionRule_v1_1, dict(RULE, metadata=3))
    [model] = error.errors()
    assert model == {
        "type": "model_type",
        "loc": ("metadata",),
        "msg": "Input should be a valid dictionary or instance of RuleMetadata",
        "ctx": {"class_name": "RuleMetadata"},
    }, model


def test_the_message_names_each_error_on_its_own_line():
    error = fails(m.DetectionRule_v1_1, dict(RULE, name=3))
    assert error.error_count() == 1
    assert str(error) == "name: Input should be a valid string", str(error)
    error = fails(
        m.DetectionRule_v1_1, dict(RULE, name=3, configurations={"sentinel": {"status": 1}})
    )
    lines = str(error).splitlines()
    assert len(lines) == error.error_count(), lines
    assert "name: Input should be a valid string" in lines, lines
    assert any(line.startswith("configurations.sentinel.status: ") for line in lines), lines
    error = fails(m.DetectionRule, 42)
    assert error.title == "DetectionRule" and str(error) == error.errors()[0]["msg"], str(error)


def test_dumps_take_pydantic_modes_and_keep_non_ascii_text():
    import json

    rule = m.DetectionRule_v1_1.model_validate(dict(RULE, name="Règle ☃"))
    assert rule.model_dump(mode="json", by_alias=True) == rule.model_dump(by_alias=True)
    assert rule.model_dump(mode="python") == rule.model_dump()
    assert (
        rule.configurations.sentinel.model_dump(mode="json", by_alias=True)["status"] == "STAGING"
    )
    try:
        rule.model_dump(mode="yaml")
    except ValueError as error:
        assert str(error) == "mode must be 'python' or 'json', not \"yaml\"", error
    else:
        raise AssertionError("an unknown mode was accepted")
    text = rule.model_dump_json()
    assert '"name": "Règle ☃"' in text and "\\u" not in text, text
    assert json.loads(text)["name"] == "Règle ☃"
    assert rule.model_dump_json(indent=2).startswith('{\n  "name": "Règle ☃",'), (
        rule.model_dump_json(indent=2)
    )

    for cls in (m.ThreatVector, m.DetectionRule_v1_1, m.SentinelConfig):
        assert cls.model_json_schema(by_alias=True) == cls.model_json_schema()
        assert cls.model_json_schema(mode="serialization") == cls.model_json_schema()
    assert "schema" in m.ObjectMetadata.model_json_schema()["properties"]
    for options, message in (
        (
            {"by_alias": False},
            "model_json_schema names the fields by their serialised names only (by_alias=True)",
        ),
        ({"mode": "python"}, "mode must be 'validation' or 'serialization', not \"python\""),
    ):
        try:
            m.ThreatVector.model_json_schema(**options)
        except ValueError as error:
            assert str(error) == message, error
        else:
            raise AssertionError(f"{options} was accepted")


def test_a_copy_updates_attributes_only():
    rule = m.DetectionRule_v1_1.model_validate(RULE)
    metadata = rule.metadata
    assert metadata.model_copy(update={"schema_id": "rule::1.1"}) == metadata
    # `schema` is the serialised name, which the conversion would read: an
    # update names attributes, and the copy refuses it before validating.
    for target, key in (
        (metadata, "schema"),
        (rule.configurations.sentinel, "schema"),
        (rule, "nothing"),
    ):
        try:
            target.model_copy(update={key: "rule::1.0"})
        except m.ValidationError as error:
            raise AssertionError(f"{key} reached validation: {error}")  # noqa: B904 -- the error is what the test reports
        except ValueError as error:
            assert str(error) == f'{type(target).__name__} has no field "{key}"', error
        else:
            raise AssertionError(f"{key} was copied")


def test_the_deprecated_pydantic_methods_are_gone():
    rule = m.DetectionRule_v1_1.model_validate(RULE)
    for name in ("model_fields", "model_construct", "model_rebuild", "model_post_init"):
        for target in (m.DetectionRule_v1_1, m.SentinelConfig, rule):
            assert not hasattr(target, name), (name, target)
    # What they pointed to stays: the fields, and validation.
    assert next(iter(m.DetectionRule_v1_1.__tide_fields__)) == ("name", "name"), (
        m.DetectionRule_v1_1.__tide_fields__
    )


SIGNAL_A = "00000000-0000-4000-8000-0000000000a1"
DEFINED = {
    "name": "Defined",
    "uuid": "00000000-0000-4000-8000-0000000000d4",
    "description": "sig",
    "severity": "Medium",
    "methodology": "analytics",
    "entities": ["Host::Process"],
    "data": {"availability": "Complete", "requirements": "logs"},
}


def objective_1_1(*signals):
    return {
        "name": "Objective",
        "metadata": {
            "uuid": "00000000-0000-4000-8002-000000000001",
            "schema": "objective::1.1",
            "version": 1,
            "created": "2026-01-01",
            "modified": "2026-01-02",
            "tlp": "clear",
        },
        "objective": {
            "priority": "High",
            "type": "Threat",
            "description": "obj",
            "composition": {"strategy": "synergetic", "description": "compose"},
            "signals": list(signals),
        },
    }


def test_an_objective_1_1_holds_definitions_and_bindings_in_the_order_written():
    document = objective_1_1({"reuse": SIGNAL_A}, DEFINED, {"reuse": SIGNAL_A.upper()})
    objective = m.DetectionObjective_v1_1.model_validate(document)
    assert type(objective.objective) is m.ObjectiveBody_v1_1
    kinds = [type(entry) for entry in objective.objective.signals]
    assert kinds == [m.SignalBinding, m.DetectionSignal, m.SignalBinding]
    assert [
        entry.reuse for entry in objective.objective.signals if isinstance(entry, m.SignalBinding)
    ] == [
        SIGNAL_A,
        SIGNAL_A.upper(),
    ]
    assert objective.objective.signals[1].uuid == DEFINED["uuid"]
    dumped = objective.model_dump(exclude_none=True)
    assert dumped["objective"]["signals"][0] == {"reuse": SIGNAL_A}
    assert dumped["objective"]["signals"][1]["uuid"] == DEFINED["uuid"]
    assert m.DetectionObjective_v1_1.model_validate(dumped) == objective
    assert m.SignalBinding.model_validate({"reuse": SIGNAL_A}).model_dump() == {"reuse": SIGNAL_A}
    assert m.SignalBinding.__tide_fields__ == [("reuse", "reuse")]


def test_an_objective_1_1_refuses_a_mixed_entry_and_a_reuse_that_is_no_uuid_v4():
    mixed = fails(m.DetectionObjective_v1_1, objective_1_1({"reuse": SIGNAL_A, "name": "n"}))
    assert [(e["type"], e["loc"]) for e in mixed.errors()] == [
        ("signal_entry_mixed", ("objective", "signals", 0))
    ]
    bad = fails(m.DetectionObjective_v1_1, objective_1_1(DEFINED, {"reuse": "not-a-uuid"}))
    assert [(e["type"], e["loc"]) for e in bad.errors()] == [
        ("invalid_uuid", ("objective", "signals", 1, "reuse"))
    ]
    # objective::1.0 holds definitions only: a binding is an unknown key there.
    old = objective_1_1({"reuse": SIGNAL_A})
    old["metadata"]["schema"] = "objective::1.0"
    assert ("extra_forbidden", ("objective", "signals", 0, "reuse")) in [
        (e["type"], e["loc"]) for e in fails(m.DetectionObjective, old).errors()
    ]


def test_a_search_takes_a_language_with_elastic_alone():
    """#4490: `response.procedure.searches[].language`."""

    def rule(**search):
        searches = [{"purpose": "p", "query": "q", **search}]
        return RULE | {"response": {"procedure": {"analysis": "a", "searches": searches}}}

    model = m.DetectionRule_v1_1.model_validate(rule(system="elastic", language="esql"))
    assert model.response.procedure.searches[0].language == "esql"
    model = m.DetectionRule_v1_1.model_validate(rule(system="sentinel"))
    assert model.response.procedure.searches[0].language is None
    for system, language in (("elastic", "kql"), ("sentinel", "kuery")):
        error = fails(m.DetectionRule_v1_1, rule(system=system, language=language))
        assert "language" in str(error)
