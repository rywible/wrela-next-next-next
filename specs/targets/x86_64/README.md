# Layer-4 Target: x86_64 (`specs/targets/x86_64/`)

**Status:** Placeholder only. No x86_64 ISA specification, code generator, or native launcher is implemented yet.

## Planned boundary

When an opt-in x86_64 execution target is added after Stage 4:

- This directory will hold only the human-audited flat x86_64 ISA/ABI binding tables (built over the `0x07` derived machine library in `archive/theories/`) and a thin native launcher.
- Untrusted instruction selection, register allocation, and scheduling will live in `archive/` and prove refinement against the audited binding tables checked by `core/`.
- Adding this target will require zero changes to `core/`.
