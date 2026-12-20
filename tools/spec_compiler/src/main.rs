#![forbid(unsafe_code)]

use std::{env, fs, path::Path, process};
use spec_compiler::compile_file;

fn run(args: &[String]) -> Result<(), String> {
    if args.get(1).map(String::as_str) != Some("compile") {
        return Err("usage: spec-compiler compile <input.rs> --out <output.holb> [--print-canonical]".into());
    }
    let (mut input, mut out, mut print_canon, mut i) = (None, None, false, 2);
    while i < args.len() {
        match args[i].as_str() {
            "--out" => { let p = args.get(i + 1).ok_or("missing --out value")?.as_str(); if out.replace(p).is_some() { return Err("duplicate --out".into()); } i += 2; }
            "--print-canonical" => { print_canon = true; i += 1; }
            a if a.starts_with("--") => return Err(format!("unknown flag: {a}")),
            a => { if input.replace(a).is_some() { return Err(format!("unexpected arg: {a}")); } i += 1; }
        }
    }
    let (input, out) = (input.ok_or("missing <input.rs>")?, out.ok_or("missing --out <output.holb>")?);
    let spec = compile_file(Path::new(input)).map_err(|e| e.to_string())?;
    if let Some(p) = Path::new(out).parent().filter(|p| !p.as_os_str().is_empty()) { fs::create_dir_all(p).map_err(|e| e.to_string())?; }
    fs::write(out, &spec.holb).map_err(|e| format!("write {out}: {e}"))?;
    if print_canon { print!("{}", spec.format_canonical()); }
    Ok(())
}

fn main() { if let Err(e) = run(&env::args().collect::<Vec<_>>()) { eprintln!("ERR: {e}"); process::exit(1); } }
