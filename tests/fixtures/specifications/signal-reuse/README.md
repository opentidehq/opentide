# Signal reuse workspaces (RFC 0011)

Two workspaces of `threat::1.0`, `objective::1.0`, `objective::1.1` and `rule::1.0` documents, and `expected.json`, written by hand from [RFC 0011](../../../rfcs/0011-signal-reuse.md) and [objective-1.1](../../../specs/objects/objective-1.1.md).

- `valid/`: none of RFC 0011's codes. `expected.json` lists each objective's effective signals, each rule's direct and indirect coverage with their threats, the rules that implement each signal, and every object's MISP `opentide-relation` values.
- `invalid/`: every cross-file code of [validation.md](../../../specs/validation.md#signal-bindings), at its path, and the effective signals and MISP relations that result. The single-file codes are in `fixtures/invalid/`.

Index order: families `threat`, `objective`, `rule`; inside a family, the paths below the workspace directory in byte order; inside a file, `metadata.uuid` and then each definition in list order. `scripts/test_rfc_0011.py` checks a reference reading of the rules against `expected.json`; an implementation vendors this directory and checks its own. Lists that are sets (`threats`, the rules implementing a signal) are sorted in `expected.json`; `indirect` and `via` are in ascending UUID order, as the RFC requires.
