# yara_engine_version

This YARA uses a feature newer than the YARA engine the platform's oldest agents run: those agents do not load the rule.

Severity: warning. Reported by `opentide lint` (its `queries` check) on a HarfangLab rule (`harfanglab`). HarfangLab's agents run YARA 4.5 (agent 3.7 or later), 4.3 or 4.2, so what YARA added after 4.2 is flagged, and the message names the agents that do not load the rule. `opentide validate` does not fail on it.

- From YARA 4.3: the not operator `~` in a hex string, a set of strings `at` an offset (`any of ($a*) at 0`), a `for … in` loop over text strings, the `string` module, `math.to_string`, `elf.telfhash`, `elf.import_md5`, `dotnet.classes`, `dotnet.number_of_classes`, `pe.import_rva`, `pe.delayed_import_rva`, `pe.delayed_import_details` (YARA 4.2 names it `delay_import_details`) and the `rva` of `pe.import_details[i].functions[j]`.
- From YARA 4.4: `pe.export_details[i].rva`.
- From YARA 4.5: a `$_` string the condition does not use.

The module members are what libyara's modules declare at one release and not at the one before. A use of a structure warns once, at the structure.

## Example

```yaml
configurations:
  harfanglab:
    yara:
      signature: |
        import "elf"
        rule Elf_Telfhash {
          meta:
            context = "file"
          condition:
            elf.telfhash() == "t1abc"
        }
```

## How to fix

Write the condition with what YARA 4.2 has, or keep the feature if every agent the rule is meant for runs a newer YARA (agent 3.7 or later runs 4.5). Then run `opentide lint --check queries` again.

```yaml
        import "elf"
        rule Elf_Sections {
          meta:
            context = "file"
          condition:
            elf.number_of_sections > 3
        }
```
