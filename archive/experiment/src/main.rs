#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::{env, process};

use archive_experiment::experiment::{format_report, run_demo};

fn parse_demo_cas(args: &[String]) -> Result<PathBuf, String> {
    match args {
        [sub, flag, dir] if sub == "demo" && flag == "--cas" => Ok(PathBuf::from(dir)),
        _ => Err("usage: archive-experiment demo --cas <dir>".to_owned()),
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let cas_dir = match parse_demo_cas(&args) {
        Ok(dir) => dir,
        Err(msg) => {
            eprintln!("ERR: {msg}");
            process::exit(1);
        }
    };

    match run_demo(&cas_dir) {
        Ok(report) => {
            print!("{}", format_report(&report));
        }
        Err(err) => {
            eprintln!("ERR: {err}");
            process::exit(1);
        }
    }
}
