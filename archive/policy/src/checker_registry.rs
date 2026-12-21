use holw_core::core::{Core, RegisteredChecker};
use holw_core::sha256::Hash;

pub fn resolve_checker_by_hash<'a>(
    core: &'a Core,
    checker_hash: &Hash,
) -> Option<&'a RegisteredChecker> {
    core.checker_registry()
        .iter()
        .find(|reg| reg.checker_id != 0 && reg.checker_hash == *checker_hash)
}

pub fn resolve_checker_id_by_hash(core: &Core, checker_hash: &Hash) -> Option<u32> {
    resolve_checker_by_hash(core, checker_hash).map(|reg| reg.checker_id)
}

pub fn resolve_checker_hash_by_id(core: &Core, checker_id: u32) -> Option<Hash> {
    core.get_checker(checker_id)
        .filter(|reg| reg.checker_id != 0)
        .map(|reg| reg.checker_hash)
}

pub fn registered_wasm_checkers(core: &Core) -> Vec<&RegisteredChecker> {
    core.checker_registry()
        .iter()
        .filter(|reg| reg.checker_id != 0)
        .collect()
}
