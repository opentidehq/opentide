#### `opentide-yara`
- **`yara_engine_version`** (always a warning) flags what YARA added after a profile's oldest engine ([#4214](https://github.com/opentidehq/opentide/issues/4214)). `ProfileData` gains `engines`, the libyara versions the platform's agents run, and `oldest_engine()`. HarfangLab's agents run `["4.5", "4.3", "4.2"]`, with `engine_agents` naming the agents on each. The module members flagged are what libyara's modules declare at v4.3.0 or v4.4.0 and not at the release before (`elf.telfhash`, `dotnet.classes`, `pe.delayed_import_details`, `pe.export_details[i].rva` among them); a structure warns once. `WARNING_CODES` holds 7 codes.
#### `opentide-core`
- **API: `codes::YARA_ENGINE_VERSION`**.
