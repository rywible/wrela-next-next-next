#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::{env, process};

use archive_submit::{
    format_mine_report, format_report, run_mine_pipeline, run_submit_pipeline, MineConfig,
    SubmitConfig,
};

enum Command {
    Run(SubmitConfig),
    Mine(MineConfig),
}

fn parse_args(args: &[String]) -> Result<Command, String> {
    let sub = args.get(1).map(String::as_str).ok_or(
        "usage: archive-submit <run|mine> --cas <dir> [--spec <path>] [--checker <path>] [--h-short <u64>] [--h-long <u64>]",
    )?;
    if sub != "run" && sub != "mine" {
        return Err(format!(
            "unknown subcommand: {sub} (expected `run` or `mine`)"
        ));
    }

    let mut cas_dir: Option<PathBuf> = None;
    let mut spec_path: Option<PathBuf> = None;
    let mut checker_path: Option<PathBuf> = None;
    let mut h_short: Option<u64> = None;
    let mut h_long: Option<u64> = None;

    let mut i = 2usize;
    while i < args.len() {
        let flag = args[i].as_str();
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {flag}"))?;
        match flag {
            "--cas" => cas_dir = Some(PathBuf::from(val)),
            "--spec" => spec_path = Some(PathBuf::from(val)),
            "--checker" => checker_path = Some(PathBuf::from(val)),
            "--h-short" => {
                h_short = Some(val.parse().map_err(|_| format!("invalid --h-short: {val}"))?)
            }
            "--h-long" => {
                h_long = Some(val.parse().map_err(|_| format!("invalid --h-long: {val}"))?)
            }
            other => return Err(format!("unexpected argument: {other}")),
        }
        i += 2;
    }

    let cas = cas_dir.ok_or("missing required --cas <dir>")?;
    if sub == "mine" {
        let mut cfg = MineConfig::with_defaults(cas);
        if let Some(p) = spec_path {
            cfg.spec_path = p;
        }
        if let Some(p) = checker_path {
            cfg.checker_v0_path = p;
        }
        return Ok(Command::Mine(cfg));
    }

    let mut cfg = SubmitConfig::with_defaults(cas);
    if let Some(p) = spec_path {
        cfg.spec_path = p;
    }
    if let Some(p) = checker_path {
        cfg.checker_v0_path = p;
    }
    if let Some(h) = h_short {
        cfg.h_short = h;
    }
    if let Some(h) = h_long {
        cfg.h_long = h;
    }
    Ok(Command::Run(cfg))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = match parse_args(&args) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("ERR: {e}");
            process::exit(1);
        }
    };
    match cmd {
        Command::Run(cfg) => match run_submit_pipeline(&cfg) {
            Ok(report) => print!("{}", format_report(&report)),
            Err(e) => {
                eprintln!("ERR: {e}");
                process::exit(1);
            }
        },
        Command::Mine(cfg) => match run_mine_pipeline(&cfg) {
            Ok(report) => print!("{}", format_mine_report(&report)),
            Err(e) => {
                eprintln!("ERR: {e}");
                process::exit(1);
            }
        },
    }
}
