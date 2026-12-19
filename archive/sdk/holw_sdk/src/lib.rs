pub const SDK_VERSION: u32 = 1;

pub const fn sdk_version() -> u32 {
    SDK_VERSION
}

#[cfg(test)]
mod tests {
    use super::sdk_version;

    #[test]
    fn sdk_version_is_v1() {
        assert_eq!(sdk_version(), 1);
    }
}
