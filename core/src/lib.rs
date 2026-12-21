#![forbid(unsafe_code)]

pub mod cas;
pub mod core;
pub mod hol;
pub mod holb;
pub mod isa;
mod pins;
mod decisions;
pub mod relation;
pub mod seed;
pub mod sha256;
pub mod wasm;
pub mod wasm_axioms;

pub mod kernel {
    pub const KERNEL_ABI_VERSION: u32 = 1;

    pub const fn abi_version() -> u32 {
        KERNEL_ABI_VERSION
    }
}

#[cfg(test)]
mod tests {
    use super::kernel;

    #[test]
    fn abi_version_is_v1() {
        assert_eq!(kernel::abi_version(), 1);
    }
}
