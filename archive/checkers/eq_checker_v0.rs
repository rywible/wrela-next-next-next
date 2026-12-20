#![no_std]

fn eval_op(op: u32, x: u32) -> u32 {
    let v: u32 = x & 15;
    if op < 8 {
        if op < 4 {
            if op < 2 {
                if op == 0 {
                    v
                } else {
                    (v + 1) & 15
                }
            } else if op == 2 {
                (v + 15) & 15
            } else {
                v ^ 15
            }
        } else if op < 6 {
            if op == 4 {
                ((v ^ 15) + 1) & 15
            } else {
                v ^ 1
            }
        } else if op == 6 {
            v ^ 8
        } else {
            v ^ 3
        }
    } else if op < 12 {
        if op < 10 {
            if op == 8 {
                v ^ 12
            } else {
                ((v << 1) | (v >> 3)) & 15
            }
        } else if op == 10 {
            ((v >> 1) | (v << 3)) & 15
        } else {
            ((v << 2) | (v >> 2)) & 15
        }
    } else if op < 14 {
        if op == 12 {
            (v << 1) & 15
        } else {
            v >> 1
        }
    } else if op == 14 {
        v & 3
    } else {
        v & 12
    }
}

fn eval_prog(op0: u32, op1: u32, x: u32) -> u32 {
    eval_op(op1, eval_op(op0, x))
}

pub fn check(packed: u32) -> u32 {
    let l0: u32 = packed & 15;
    let l1: u32 = (packed >> 4) & 15;
    let r0: u32 = (packed >> 8) & 15;
    let r1: u32 = (packed >> 12) & 15;
    let mut all_eq: u32 = 1;
    let mut x: u32 = 0;
    while x < 16 {
        let lv: u32 = eval_prog(l0, l1, x);
        let rv: u32 = eval_prog(r0, r1, x);
        if lv != rv {
            all_eq = 0;
        }
        x = x + 1;
    }
    all_eq
}
