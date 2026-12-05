#### `opentide-core`
- **A text of 4 GiB or more is refused where it enters, not read with clamped offsets** ([#2713](https://github.com/opentidehq/opentide/issues/2713)). `text_bound::check_len` and `check_text` return `TextTooLarge` for a text of `u32::MAX` bytes or more; `fits` is proved equal to the bound the lexers' and position kernels' proofs assume.
#### `opentide-workspace`
- **`read_bounded` and `check_file_len` read a file only below the text bound.** `OsFs::read` uses them: a file of 4 GiB or more is an `InvalidData` error naming the size, checked from the file's length before a byte is read.
#### `opentide-lsp`
- **`didOpen` and `didChange` refuse a document of 4 GiB or more.** The server shows an error message (`window/showMessage`); an oversize `didOpen` is not held and an oversize `didChange` closes the document. A ranged `didChange` of a document the server does not hold is now ignored, where it was applied to an empty text. Files the server reads from disk (`visibility.toml`, configuration, workspace YAML) are read below the same bound.
#### `opentide-analysis`
- **`try_highlight` and `check_text_len` refuse a text of 4 GiB or more with `TextTooLarge`.** The Python and WebAssembly hosts raise on it.
