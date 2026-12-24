//! `std::fs::read_dir` and `walkdir` panic under VS Code's WASI host, which
//! fails to close the workspace's root folder (#4885, #4909). The libraries
//! are held off the first by `clippy.toml`, and have no `walkdir`; the command line and the language
//! server, which allow that file's other entries, by this test.

use std::error::Error;
use std::path::{Path, PathBuf};

fn sources(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), Box<dyn Error>> {
    for entry in std::fs::read_dir(dir).map_err(|err| format!("{}: {err}", dir.display()))? {
        let path = entry?.path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if path.is_dir() {
            sources(&path, out)?;
        } else if path.extension().is_some_and(|ext| ext == "rs") && !name.ends_with("tests.rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// The lines of `text` that name `std`'s folder listing or `walkdir`, outside
/// the file's test module (rustfmt puts its end at the first `}` alone).
fn listings(text: &str) -> Vec<(usize, &str)> {
    let mut in_tests = false;
    let mut found = Vec::new();
    for (line, number) in text.lines().zip(1..) {
        if in_tests {
            in_tests = line != "}";
        } else if line.starts_with("mod tests {") {
            in_tests = true;
        } else if !line.trim_start().starts_with("//")
            && (line.contains("fs::read_dir")
                || line.contains("walkdir")
                || (line.trim_start().starts_with("use std::") && line.contains("read_dir")))
        {
            found.push((number, line));
        }
    }
    found
}

#[test]
fn the_command_line_and_the_server_list_folders_through_the_workspace() -> Result<(), Box<dyn Error>>
{
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("../crates");
    let mut files = Vec::new();
    for name in ["opentide-cli", "opentide-lsp"] {
        sources(&crates.join(name).join("src"), &mut files)?;
    }
    assert!(files.len() > 100, "only {} files were read", files.len());
    let mut found = Vec::new();
    for file in files {
        let text = std::fs::read_to_string(&file)?;
        for (number, line) in listings(&text) {
            found.push(format!("{}:{number}: {}", file.display(), line.trim()));
        }
    }
    assert!(
        found.is_empty(),
        "use `opentide_workspace::fs::list` or `walk`:\n{}",
        found.join("\n")
    );
    Ok(())
}

#[test]
fn a_listing_is_found_outside_the_test_module() {
    let text = "// std::fs::read_dir(x)\nlet a = std::fs::read_dir(x);\nwalkdir::WalkDir::new(x);\n\
                mod tests {\n    std::fs::read_dir(x);\n}\n\
                use std::fs::{File, read_dir};\nx.map(std::fs::read_dir);\n";
    let lines: Vec<usize> = listings(text)
        .into_iter()
        .map(|(number, _)| number)
        .collect();
    assert_eq!(lines, [2, 3, 7, 8]);
}
