#### `opentide-yara`
- **`yara_engine_version`** (always a warning) flags what YARA added after a profile's oldest engine ([#4214](https://github.com/opentidehq/opentide/issues/4214)). `ProfileData` gains `engines`, the libyara versions the platform's agents run, and `oldest_engine()`. HarfangLab's agents run `["4.5", "4.3", "4.2"]`. `WARNING_CODES` holds 7 codes.
#### `opentide-core`
- **API: `codes::YARA_ENGINE_VERSION`**.
