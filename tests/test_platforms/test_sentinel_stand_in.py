"""The Sentinel stand-in tenant answers a rule's read and delete as ARM does (#3913)."""

from __future__ import annotations

import json
import urllib.error
import urllib.request

from tests.stand_in_support import stand_in

TOKEN = "arm-access-token-for-the-stand-in"
RULES = (
    "/subscriptions/sub-0001/resourceGroups/soc-rg/providers/Microsoft.OperationalInsights/"
    "workspaces/soc/providers/Microsoft.SecurityInsights/alertRules"
)
RULE_ID = "00000000-0000-4000-8003-000000000001"


def _call(url: str, method: str, body: bytes | None = None) -> tuple[int, bytes]:
    request = urllib.request.Request(
        url,
        data=body,
        method=method,
        headers={"Authorization": f"Bearer {TOKEN}", "Content-Type": "application/json"},
    )
    try:
        with urllib.request.urlopen(request, timeout=10) as answer:
            return answer.status, answer.read()
    except urllib.error.HTTPError as error:
        return error.code, error.read()


def test_a_rule_is_read_by_id_and_a_delete_of_one_it_lacks_answers_204() -> None:
    with stand_in("sentinel", {"AZURE_CLIENT_SECRET": "stand-in"}) as base:
        rule = f"{base}{RULES}/{RULE_ID}?api-version=2025-10-01-preview"
        status, body = _call(rule, "GET")
        assert status == 404
        assert json.loads(body) == {
            "error": {
                "code": "NotFound",
                "message": f"Alert rule with id '{RULE_ID}' was not found.",
            }
        }
        assert _call(rule, "PUT", b'{"kind": "Scheduled", "properties": {}}')[0] == 201
        status, body = _call(rule, "GET")
        assert status == 200
        assert json.loads(body)["name"] == RULE_ID
        assert _call(rule, "DELETE") == (200, b"")
        # ARM's success for a rule it does not hold: "Resource does not exist".
        assert _call(rule, "DELETE") == (204, b"")
        assert _call(rule, "GET")[0] == 404
