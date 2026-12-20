#![forbid(unsafe_code)]

use std::{env, process};

use wrela_cli::{error_exit_code, execute_command_with_status, parse_cli_args};

fn main() {
    let args: Vec<String> = env::args().collect();
    let cmd = match parse_cli_args(&args) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("ERR: {e}");
            process::exit(error_exit_code(&e));
        }
    };
    match execute_command_with_status(&cmd) {
        Ok((output, exit_code)) => {
            print!("{output}");
            if exit_code != 0 {
                process::exit(exit_code);
            }
        }
        Err(e) => {
            eprintln!("ERR: {e}");
            process::exit(error_exit_code(&e));
        }
    }
}
