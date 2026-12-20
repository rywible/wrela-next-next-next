#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::path::Path;
use std::{env, fs, process};

use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::relation::{Relationship, ScoreRecord};
use holw_core::sha256::{from_hex, to_hex, Hash};
use holw_core::wasm::{DEFAULT_MAX_MEM_PAGES, MAX_MEM_PAGES};

fn es<T, E: ToString>(r: Result<T, E>) -> Result<T, String> { r.map_err(|e| e.to_string()) }
struct Flags<'a> { vals: HashMap<&'a str, &'a str>, multi: HashMap<&'a str, Vec<&'a str>>, bools: Vec<&'a str>, pos: Vec<&'a str> }

impl<'a> Flags<'a> {
    fn parse(args: &'a [String], vflags: &[&str], mflags: &[&str], bflags: &[&str], max_pos: usize) -> Result<Self, String> {
        let (mut vals, mut multi, mut bools, mut pos, mut i) = (HashMap::new(), HashMap::<&'a str, Vec<&'a str>>::new(), Vec::new(), Vec::new(), 0);
        while i < args.len() {
            let a = args[i].as_str();
            if vflags.contains(&a) {
                let v = args.get(i + 1).ok_or_else(|| format!("missing value for {a}"))?.as_str();
                if vals.insert(a, v).is_some() { return Err(format!("duplicate flag: {a}")); }
                i += 2;
            } else if mflags.contains(&a) {
                let v = args.get(i + 1).ok_or_else(|| format!("missing value for {a}"))?.as_str();
                multi.entry(a).or_default().push(v);
                i += 2;
            } else if bflags.contains(&a) { bools.push(a); i += 1; }
            else if !a.starts_with("--") && pos.len() < max_pos { pos.push(a); i += 1; }
            else { return Err(format!("unexpected arg: {a}")); }
        }
        Ok(Self { vals, multi, bools, pos })
    }
    fn req(&self, k: &str) -> Result<&'a str, String> { self.vals.get(k).copied().ok_or_else(|| format!("missing required {k}")) }
    fn u64(&self, k: &str) -> Result<u64, String> { self.req(k)?.parse().map_err(|_| format!("invalid u64 for {k}")) }
    fn hash(&self, k: &str) -> Result<Hash, String> { from_hex(self.req(k)?).ok_or_else(|| format!("invalid hex hash for {k}")) }
    fn opt_hash(&self, k: &str) -> Result<Option<Hash>, String> { self.vals.get(k).map(|s| from_hex(s).ok_or_else(|| format!("invalid hex hash for {k}"))).transpose() }
    fn hashes(&self, k: &str) -> Result<Vec<Hash>, String> {
        let Some(vs) = self.multi.get(k) else { return Ok(Vec::new()) };
        vs.iter().map(|s| from_hex(s).ok_or_else(|| format!("invalid hex hash for {k}"))).collect()
    }
    fn opt_max_mem_pages(&self) -> Result<u32, String> {
        match self.vals.get("--max-mem-pages") {
            None => Ok(DEFAULT_MAX_MEM_PAGES),
            Some(s) => {
                let n: u32 = s.parse().map_err(|_| "invalid u32 for --max-mem-pages".to_owned())?;
                if n > MAX_MEM_PAGES { return Err(format!("--max-mem-pages must be <= {MAX_MEM_PAGES}")); }
                Ok(n)
            }
        }
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let (sub, rest) = (args.get(1).map(String::as_str).ok_or("missing subcommand")?, args.get(2..).unwrap_or(&[]));
    match sub {
        "put-wasm" => { let f = Flags::parse(rest, &["--cas"], &[], &[], 1)?; println!("{}", to_hex(&es(es(CasStore::open(Path::new(f.req("--cas")?)))?.put_wasm(&es(fs::read(f.pos.first().ok_or("missing <file.wasm>")?))?))?)); }
        "admit" => {
            let f = Flags::parse(rest, &["--cas", "--proof", "--rel", "--max-mem-pages"], &["--allow-checker-bridge"], &[], 0)?;
            let rel = Relationship::parse_cli(f.vals.get("--rel").copied().unwrap_or("theorem"))?;
            let bridges = f.hashes("--allow-checker-bridge")?;
            let e = es(es(Core::open_with_options(Path::new(f.req("--cas")?), f.opt_max_mem_pages()?, &bridges))?.admit(&es(fs::read(f.req("--proof")?))?, rel))?;
            println!("{}\n{}", to_hex(&e.thm_hash), e.to_json_line());
        }
        "replay" => {
            let f = Flags::parse(rest, &["--cas", "--max-mem-pages"], &["--allow-checker-bridge"], &[], 0)?;
            let bridges = f.hashes("--allow-checker-bridge")?;
            let core = es(Core::replay_with_options(Path::new(f.req("--cas")?), f.opt_max_mem_pages()?, &bridges))?;
            let active = core.conditional_checker_bridges();
            if core.checker_registry().len() == 1 {
                println!("OK: replayed {} entries ({} wasm modules)", core.entries().len(), core.wasm_count());
            } else {
                println!("OK: replayed {} entries ({} wasm modules, conditional_bridges={})", core.entries().len(), core.wasm_count(), active.len());
            }
        }
        "record-score" => {
            let f = Flags::parse(rest, &["--cas", "--module", "--split", "--solved", "--total", "--search-fuel", "--cert-prod-fuel", "--check-fuel", "--archive-fuel", "--install-fuel", "--wall-ns", "--note"], &[], &[], 0)?;
            let split = f.req("--split")?;
            if split == "godel_activation" { return Err("split godel_activation is reserved".into()); }
            let rec = ScoreRecord {
                module_hash: f.hash("--module")?, split: split.into(), solved: f.u64("--solved")?, total: f.u64("--total")?,
                search_fuel: f.u64("--search-fuel")?, cert_prod_fuel: f.u64("--cert-prod-fuel")?, check_fuel: f.u64("--check-fuel")?,
                archive_fuel: f.u64("--archive-fuel")?, install_fuel: f.u64("--install-fuel")?, wall_ns: f.u64("--wall-ns")?,
                note: f.vals.get("--note").copied().unwrap_or("").into(),
            };
            es(es(CasStore::open(Path::new(f.req("--cas")?)))?.append_score(&rec))?; println!("{}", rec.to_json_line());
        }
        "inspect" => {
            let f = Flags::parse(rest, &["--cas", "--module", "--spec", "--max-mem-pages"], &["--allow-checker-bridge"], &["--scores"], 0)?;
            let dir = Path::new(f.req("--cas")?);
            if f.bools.contains(&"--scores") {
                if !dir.is_dir() { return Err("cas directory not found".into()); }
                for s in es(es(CasStore::open(dir))?.read_scores())? { println!("{}", s.to_json_line()); }
            } else {
                let bridges = f.hashes("--allow-checker-bridge")?;
                let core = es(Core::replay_with_options(dir, f.opt_max_mem_pages()?, &bridges))?;
                let list = match (f.opt_hash("--module")?, f.opt_hash("--spec")?) {
                    (Some(m), None) => core.by_module(&m), (None, Some(s)) => core.by_spec(&s),
                    (None, None) => core.entries().iter().collect(), (Some(_), Some(_)) => return Err("cannot combine --module and --spec".into()),
                };
                for e in list { println!("{}", e.to_json_line()); }
            }
        }
        other => return Err(format!("unknown subcommand: {other}")),
    }
    Ok(())
}

fn main() { if let Err(e) = run(&env::args().collect::<Vec<_>>()) { eprintln!("ERR: {e}"); process::exit(1); } }
