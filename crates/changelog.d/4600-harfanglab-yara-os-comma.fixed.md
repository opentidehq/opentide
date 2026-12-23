#### `opentide-analysis`
- **A HarfangLab decomposed YARA rule's comma-joined `meta.os` is assembled as the systems it joins** ([#4600](https://github.com/opentidehq/opentide/issues/4600)). For `os: 'Windows,Linux'`, the rule the YARA engine checks writes `file` as `file.pe,file.elf`, exactly as for `os: [Windows, Linux]` and as deploy writes it. `harfanglab_yara_os` checks each joined system: an unknown system or a repeated one is reported, and so is a blank beside a comma.
#### `opentide-core`
- **`harfanglab_yara_os`'s description** says a value may join several systems with commas and no blanks ([#4600](https://github.com/opentidehq/opentide/issues/4600)).
