#![forbid(unsafe_code)]

use std::{env, process};

use wrela_cli::{error_exit_code, execute_command, parse_cli_args};

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = match parse_cli_args(&args) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("ERR: {e}");
            process::exit(error_exit_code(&e));
        }
    };
    match execute_command(&cmd) {
        Ok(output) => print!("{output}"),
        Err(e) => {
            eprintln!("ERR: {e}");
            process::exit(error_exit_code(&e));
        }
    }
}
