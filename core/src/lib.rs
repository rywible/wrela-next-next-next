#![forbid(unsafe_code)]

pub mod seed;

pub mod kernel {
    pub const KERNEL_ABI_VERSION: u32 = 2;

    pub const fn abi_version() -> u32 {
        KERNEL_ABI_VERSION
    }
}

#[cfg(test)]
mod tests {
    use super::kernel;

    #[test]
    fn abi_version_is_v2() {
        assert_eq!(kernel::abi_version(), 2);
    }
}
