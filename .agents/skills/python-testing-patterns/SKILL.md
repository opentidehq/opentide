---
name: python-testing-patterns
description: Implement comprehensive testing strategies with pytest, fixtures, mocking, and test-driven development. Use when writing Python tests, setting up test suites, or implementing testing best practices.
---

# Python Testing Patterns

## opentide: mock I/O, not the core

Stand in for the network (a tenant on loopback, `tests/stand_in_support.py`), never for the Rust
core's parsing, planning or output: the SDK and the console script run the real thing.

CLI first-user YAML shape (unquoted dates, tide_corpus): [cli-e2e-testing](../cli-e2e-testing/SKILL.md).
