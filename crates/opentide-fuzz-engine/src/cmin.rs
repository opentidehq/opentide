//! `cmin`: a corpus cut to the smallest input for each edge (#2762).
//!
//! The model is libFuzzer's `-merge=1`: every input is run once, each edge (a counter with a
//! non-zero value) goes to the smallest input that covers it, and the inputs that own an edge are
//! kept. The union of the edges of the kept inputs is the union of all of them, by construction
//! (`edges_kept`, counted from the first pass, so that a mistake in the choice shows); a second
//! pass runs the kept inputs again in fresh processes and counts (`edges_rerun`). The two differ
//! by a few edges on a target whose coverage moves from run to run (a `HashMap`'s order, a thread's
//! timing): measured on `kql`, the same corpus covers between 6,296 and 6,302 edges in
//! three runs.
//!
//! The inputs run in a child process (`trace`) that prints one line of edges per input as it
//! goes: an input that kills it (a crash, a hang, too much memory) is skipped, and the child is
//! started again after it, which an in-process loop could not do.

use crate::engine::{self, RunFn};
use crate::guard;
use anyhow::{Context, Result, bail};
use arbitrary::Unstructured;
use std::collections::{BTreeSet, HashMap};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// What `cmin` is given.
#[derive(Debug)]
pub struct Options {
    /// The engine, which runs the traces.
    pub exe: PathBuf,
    /// The target.
    pub target: String,
    /// The folders of inputs.
    pub dirs: Vec<PathBuf>,
    /// Where the kept inputs go; one of `dirs` (the only one) to minimise it in place.
    pub out: PathBuf,
    /// The resident-set cap of a trace, in megabytes.
    pub rss_limit_mb: u64,
}

/// What `cmin` did.
#[derive(Debug, PartialEq, Eq)]
pub struct Outcome {
    /// Inputs read.
    pub inputs: usize,
    /// Inputs kept.
    pub kept: usize,
    /// Bytes of the inputs read.
    pub bytes_before: u64,
    /// Bytes of the inputs kept.
    pub bytes_after: u64,
    /// Edges of all the inputs, in the first pass.
    pub edges_before: usize,
    /// Edges of the kept inputs, in the same pass: equal to `edges_before` unless the choice is wrong.
    pub edges_kept: usize,
    /// Edges of the kept inputs, run again in fresh processes.
    pub edges_rerun: usize,
    /// Inputs that killed the trace and were left out.
    pub skipped: Vec<PathBuf>,
}

/// One input and the edges it covers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Traced {
    /// The file.
    pub path: PathBuf,
    /// Its size.
    pub size: u64,
    /// The edges it covers (indices over the counter regions, ascending).
    pub edges: Vec<u32>,
}

/// The inputs to keep: sorted by size, then path, each edge goes to the first input that covers
/// it and those owners are kept (indices into `traced`, ascending).
#[must_use]
pub fn choose(traced: &[Traced]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..traced.len()).collect();
    order.sort_by(|&a, &b| {
        (traced[a].size, &traced[a].path).cmp(&(traced[b].size, &traced[b].path))
    });
    let mut owner: HashMap<u32, usize> = HashMap::new();
    for &index in &order {
        for &edge in &traced[index].edges {
            owner.entry(edge).or_insert(index);
        }
    }
    let kept: BTreeSet<usize> = owner.into_values().collect();
    kept.into_iter().collect()
}

/// The number of distinct edges of `traced`.
#[must_use]
pub fn union_size(traced: &[Traced]) -> usize {
    traced
        .iter()
        .flat_map(|input| input.edges.iter().copied())
        .collect::<BTreeSet<_>>()
        .len()
}

/// The edges `maps` hold a counter for, numbered across the maps as one: the second map's first
/// counter follows the first map's last.
fn touched_edges(maps: &[&[u8]]) -> Vec<usize> {
    let mut edges = Vec::new();
    let mut base = 0usize;
    for map in maps {
        for (at, counter) in map.iter().enumerate() {
            if *counter != 0 {
                edges.push(base + at);
            }
        }
        base += map.len();
    }
    edges
}

/// The `trace` child: runs each input of `list` from line `from`, and prints `<line>\t<edges>`
/// as it finishes one.
///
/// # Errors
/// When the list or an input cannot be read.
pub fn trace_child(
    run: RunFn,
    list: &Path,
    from: usize,
    sidecar: &Path,
    rss_limit_mb: u64,
) -> Result<()> {
    guard::install(guard::Config {
        target: String::from("trace"),
        sink: guard::Sink::File(sidecar.to_path_buf()),
        rss_limit_mb,
        timeout: guard::EXEC_TIMEOUT,
    })
    .context("start the monitor")?;
    let paths = std::fs::read_to_string(list).with_context(|| list.display().to_string())?;
    let mut maps = engine::maps();
    let stdout = std::io::stdout();
    for (line, path) in paths.lines().enumerate().skip(from) {
        let bytes = std::fs::read(path).with_context(|| path.to_string())?;
        for map in &mut maps {
            map.iter_mut().for_each(|counter| *counter = 0);
        }
        guard::enter(&bytes);
        let _ = run(&mut Unstructured::new(&bytes));
        guard::leave();
        let slices: Vec<&[u8]> = maps.iter().map(|map| &**map).collect();
        let edges: Vec<String> = touched_edges(&slices)
            .iter()
            .map(usize::to_string)
            .collect();
        let mut out = stdout.lock();
        writeln!(out, "{line}\t{}", edges.join(","))?;
        out.flush()?;
    }
    Ok(())
}

/// Traces `files` through children of the engine; an input that kills one is `None`.
///
/// # Errors
/// When the engine cannot be started.
pub fn trace_all(
    exe: &Path,
    target: &str,
    files: &[PathBuf],
    rss_limit_mb: u64,
) -> Result<Vec<Option<Vec<u32>>>> {
    let scratch = tempfile::tempdir().context("make a scratch directory")?;
    let list = scratch.path().join("list");
    let mut text = String::new();
    for path in files {
        text.push_str(&path.display().to_string());
        text.push('\n');
    }
    std::fs::write(&list, text)?;
    let mut results: Vec<Option<Vec<u32>>> = vec![None; files.len()];
    let mut done = 0;
    while done < files.len() {
        let mut child = Command::new(exe)
            .args(["trace", target])
            .arg("--list")
            .arg(&list)
            .args(["--from", &done.to_string()])
            .arg("--sidecar")
            .arg(scratch.path().join("signature.json"))
            .args(["--rss-limit-mb", &rss_limit_mb.to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .spawn()
            .context("run the engine's trace")?;
        let stdout = child.stdout.take().context("the trace has no output")?;
        for line in BufReader::new(stdout).lines() {
            let line = line?;
            let Some((index, edges)) = line.split_once('\t') else {
                continue;
            };
            let index: usize = index.parse().context("a trace line has no index")?;
            let edges = edges
                .split(',')
                .filter(|edge| !edge.is_empty())
                .map(str::parse)
                .collect::<Result<Vec<u32>, _>>()
                .context("a trace line has an edge that is no number")?;
            if let Some(slot) = results.get_mut(index) {
                *slot = Some(edges);
            }
            done = index + 1;
        }
        let status = child.wait()?;
        if done < files.len() {
            if status.success() {
                bail!("the trace ended before the list did, and cleanly");
            }
            // The input after the last one printed killed it: left out, and on.
            done += 1;
        }
    }
    Ok(results)
}

/// The folders a minimisation in place must leave alone: what git holds (a crate's `seeds/` and
/// `regressions/`, `crates/testdata`). `cmin` without an `--out` deletes the inputs it drops.
#[must_use]
pub fn is_committed(path: &Path) -> bool {
    let path = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    path.components().any(|part| {
        matches!(
            part.as_os_str().to_str(),
            Some("seeds" | "regressions" | "testdata" | "conformance")
        )
    })
}

/// Runs `cmin`.
///
/// # Errors
/// When a folder cannot be read or written, or when it would drop inputs in place from a
/// folder git holds.
pub fn cmin(options: &Options) -> Result<Outcome> {
    let mut files = Vec::new();
    for dir in &options.dirs {
        if !dir.is_dir() {
            bail!("{} is not a folder", dir.display());
        }
        files.extend(crate::crashes::inputs(dir)?);
    }
    let in_place = options.dirs.len() == 1 && options.dirs[0] == options.out;
    if in_place && is_committed(&options.dirs[0]) {
        bail!(
            "{} holds committed inputs (seeds, regressions, testdata): minimising it in place would delete \
             them. Give an --out folder",
            options.dirs[0].display()
        );
    }
    if options.dirs.len() > 1 && options.dirs.contains(&options.out) {
        bail!("--out is one of the folders being read: give a folder of its own");
    }
    let results = trace_all(&options.exe, &options.target, &files, options.rss_limit_mb)?;
    let mut traced = Vec::new();
    let mut skipped = Vec::new();
    for (path, edges) in files.iter().zip(results) {
        match edges {
            Some(edges) => traced.push(Traced {
                size: std::fs::metadata(path)?.len(),
                path: path.clone(),
                edges: edges
                    .into_iter()
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect(),
            }),
            None => skipped.push(path.clone()),
        }
    }
    let kept = choose(&traced);
    std::fs::create_dir_all(&options.out)?;
    let keep: BTreeSet<&Path> = kept.iter().map(|&i| traced[i].path.as_path()).collect();
    if in_place {
        for input in &traced {
            if !keep.contains(input.path.as_path()) {
                std::fs::remove_file(&input.path)?;
            }
        }
    } else {
        for path in &keep {
            let name = path.file_name().context("an input has no name")?;
            let to = options.out.join(name);
            if !to.exists() {
                std::fs::copy(path, &to)?;
            }
        }
    }
    // The second pass: what the kept inputs cover, run again.
    let kept_paths: Vec<PathBuf> = if in_place {
        kept.iter().map(|&i| traced[i].path.clone()).collect()
    } else {
        kept.iter()
            .filter_map(|&i| {
                traced[i]
                    .path
                    .file_name()
                    .map(|name| options.out.join(name))
            })
            .collect()
    };
    let again = trace_all(
        &options.exe,
        &options.target,
        &kept_paths,
        options.rss_limit_mb,
    )?;
    let after: BTreeSet<u32> = again.into_iter().flatten().flatten().collect();
    Ok(Outcome {
        inputs: files.len(),
        kept: kept.len(),
        bytes_before: traced.iter().map(|input| input.size).sum(),
        bytes_after: kept.iter().map(|&i| traced[i].size).sum(),
        edges_before: union_size(&traced),
        edges_kept: union_size(&kept.iter().map(|&i| traced[i].clone()).collect::<Vec<_>>()),
        edges_rerun: after.len(),
        skipped,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn input(name: &str, size: u64, edges: &[u32]) -> Traced {
        Traced {
            path: PathBuf::from(name),
            size,
            edges: edges.to_vec(),
        }
    }

    #[test]
    fn each_edge_goes_to_the_smallest_input_that_covers_it() {
        let traced = [
            input("big", 100, &[1, 2, 3, 4]),
            input("small", 5, &[1, 2]),
            input("medium", 50, &[2, 3]),
            input("zz-same-as-small", 5, &[1]),
        ];
        // small owns 1 and 2; medium owns 3 (the smallest of big and medium); big owns 4.
        let kept: Vec<&str> = choose(&traced)
            .into_iter()
            .map(|i| traced[i].path.to_str().expect("a name"))
            .collect();
        assert_eq!(kept, ["big", "small", "medium"]);
        let covered: BTreeSet<u32> = choose(&traced)
            .into_iter()
            .flat_map(|i| traced[i].edges.clone())
            .collect();
        assert_eq!(covered.len(), union_size(&traced), "no edge is lost");
    }

    #[test]
    fn what_git_holds_is_not_minimised_in_place() {
        for committed in [
            "crates/opentide-fuzz/seeds/kql",
            "/w/crates/opentide-fuzz/regressions/spl/x",
            "crates/testdata/corpus/kql",
            "crates/testdata/conformance/external/spl",
        ] {
            assert!(is_committed(Path::new(committed)), "{committed}");
        }
        for run in ["target/fuzz-out/kql/corpus", "/tmp/a/corpus", "out"] {
            assert!(!is_committed(Path::new(run)), "{run}");
        }
    }

    #[test]
    fn ties_go_to_the_first_path_and_an_input_without_edges_is_dropped() {
        let traced = [
            input("b", 5, &[1]),
            input("a", 5, &[1]),
            input("none", 1, &[]),
        ];
        let kept = choose(&traced);
        assert_eq!(kept.len(), 1);
        assert_eq!(traced[kept[0]].path, PathBuf::from("a"));
        assert!(choose(&[]).is_empty());
        assert_eq!(union_size(&[]), 0);
    }

    #[test]
    fn edges_are_numbered_across_every_map() {
        let first = [0_u8, 3, 0];
        let second = [1_u8, 0, 9, 0];
        let third = [0_u8, 0, 5];
        assert_eq!(touched_edges(&[&first, &second, &third]), [1, 3, 5, 9]);
        assert_eq!(touched_edges(&[&first]), [1]);
        assert!(touched_edges(&[]).is_empty());
        assert!(touched_edges(&[&[0, 0], &[0]]).is_empty());
    }

    #[test]
    fn out_may_not_be_one_of_several_folders_read_but_may_be_the_only_one() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let (one, two) = (dir.path().join("one"), dir.path().join("two"));
        std::fs::create_dir_all(&one).expect("a folder");
        std::fs::create_dir_all(&two).expect("a folder");
        let options = |dirs: Vec<PathBuf>, out: PathBuf| Options {
            exe: dir.path().join("no-such-engine"),
            target: String::from("plant-bytes"),
            dirs,
            out,
            rss_limit_mb: 0,
        };
        let error = cmin(&options(vec![one.clone(), two.clone()], two.clone()))
            .expect_err("out is read as well");
        assert!(
            format!("{error:#}").contains("--out is one of the folders"),
            "{error:#}"
        );
        // The only folder, in place and not committed: the check passes, and the trace of its
        // inputs is what fails here, with no engine to start.
        std::fs::write(one.join("a"), "x").expect("an input");
        let error = cmin(&options(vec![one.clone()], one.clone())).expect_err("no engine");
        assert!(
            !format!("{error:#}").contains("--out is one of"),
            "{error:#}"
        );
        assert!(!format!("{error:#}").contains("committed"), "{error:#}");
    }
}
