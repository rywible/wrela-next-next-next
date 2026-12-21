# Category-2 Target Specification: Web (`specs/targets/web/`)

This directory defines Wrela's human-audited **Category-2 Web target boundary** (Stage 6 `PR-65` Step 1): a flat, strictly conservative `.hol` v2 `DefConst` specification ([`dom_canvas.hol`](dom_canvas.hol)) paired with a dumb, fail-closed browser effect launcher ([`effect_launcher.mjs`](effect_launcher.mjs), `<= 150` nbnc LOC).

## Epistemic Boundary

- **Zero axioms (`DefConst` only):** Every form in [`dom_canvas.hol`](dom_canvas.hol) is a closed, binder-consistent, well-typed HOL-W `(def <ext_hex> <arity> <term>)` sealed with a `v2:sha512+sha3_512` canonical `(pin <256hex>)` under `WRELA-V2-HOLFILE\0`.
- **Canonical `.hol` v2 byte-exact format:** Zero inline comments and zero blank lines so `holw_sdk::v2::print_hol_v2_file(&parse_hol_v2(&raw, true)?) == raw` holds byte-for-byte.
- **Disjoint ID block (`0x3039_xxxx`):** Strictly owns `0x3039_0000..=0x3039_2FFF` per Lock 3 (`stage6_locked_abi_spec.md` §1.1, §4.2), referencing only canonical reconciled `0x07` primitives (`bool`, `Pair`, `Nat`, `List`, `Append`, `Nib`, `Byte`, `Bytes`).
- **Balanced AST layout:** All tables use pairwise-balanced binary trees (`0x3039_0004..0005`) and chunked byte strings (`0x3039_0006`), keeping maximum AST depth at `16` (`<= 64 << 1024`).
- **Pay-per-target opt-in:** Non-browser deployments incur zero dependency on `specs/targets/web/`. Adding this target requires zero edits to `core/`.

## [`dom_canvas.hol`](dom_canvas.hol) ID Map (`0x3039_xxxx`, `target_id = 0x0006`)

| ID range | Name / Group | Contents |
| --- | --- | --- |
| `0x3039_0000..0x3039_000B` | Target metadata & helpers | `WEB_TARGET_ID = 0x0006`, `WEB_FORMAT_IDS = (4 /*DetWasm*/, 6 /*HolwSeedWasm*/)`, `WEB_NAT_OF_U16`, `WEB_NAT_OF_U32`, balanced `WEB_TBL_LEAF`/`WEB_TBL_NODE`/`WEB_BYTES_CAT`, `WEB_LAUNCHER_LOC_CAP = 150`, `WEB_KSEED_WASM_CAP = 65536`, `WEB_KSEED_MAX_MEM_PAGES = 8192` (`512 MiB`), export `"wrela_step"`, and Web effect tag list `[0x10, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25]`. |
| `0x3039_0010..0x3039_0013` | Row constructors | Conservative `Pair`-encoded constructors `DOM_OP_ROW`, `ALLOW_ENTRY_ROW`, `WGFX_FIELD_ROW`, and `WEB_EFFECT_ROW`. |
| `0x3039_0101..0x3039_0106`, `0x3039_010F` | 6-op `DomPatch` table (`0x20`) | `0x01 CreateNode(id, tag_enum)`, `0x02 RemoveNode(id)`, `0x03 AppendChild(parent, child)`, `0x04 SetText(id, utf8)` (`textContent` only), `0x05 SetAttr(id, attr_enum, val)` (allowlist `setAttribute` only), `0x06 BindEvent(id, event_enum, tag)` (`addEventListener` only), rooted at `DOM_PATCH_OP_TABLE`. |
| `0x3039_0110..0x3039_0120`, `0x3039_012F` | Closed safe `tag_enum` (17) | `0x00..0x10`: `div`, `span`, `p`, `button`, `input`, `ul`, `li`, `table`, `tr`, `td`, `th`, `form`, `label`, `h1`, `h2`, `h3`, `canvas`. |
| `0x3039_0130..0x3039_0137`, `0x3039_013F` | Banned tags (8) | Explicitly rejected (`allowed = false`): `script`, `iframe`, `object`, `embed`, `style`, `svg`, `link`, `meta`. |
| `0x3039_0140..0x3039_014A`, `0x3039_014F` | Closed safe `attr_enum` (11) | `0x00..0x0A`: `id`, `class`, `type`, `value`, `placeholder`, `disabled`, `aria-label`, `role`, `tabindex` (DOM `tabIndex`), `width`, `height`. |
| `0x3039_0150..0x3039_015C`, `0x3039_015F` | XSS ban list (13) | Explicitly rejected (`allowed = false`): attributes `on*`, `href`, `src`, `srcdoc`, `style`; URI schemes `javascript:`, `data:text/html`; sinks `innerHTML`, `outerHTML`, `insertAdjacentHTML`, `document.write`, `eval`, `Function`. |
| `0x3039_0160..0x3039_0165`, `0x3039_016F` | Closed safe `event_enum` (6) | `0x00..0x05`: `click`, `input`, `change`, `submit`, `keydown`, `keyup`. |
| `0x3039_1000..0x3039_102F` | `<canvas>` `WGFX` scanout (`0x21`) | Exact 36-byte LE header `magic("WGFX") \|\| le32(frame_id, w, h, dx, dy, dw, dh, rgba_len)` followed by `rgba[rgba_len]` (`4` BPP RGBA8Unorm, max dim `8192`, max `64 MiB`), plus command modes `0x01 writeTextureRGBA8` and `0x02 presentGpuTexture` (pairing with WebGPU `0x33` zero-readback present). |
| `0x3039_2000..0x3039_201F` | `EvictableOriginStorage` (`0x3032`) & Web effects | Binds `0x24 OriginPutFlush` and `0x25 OriginGet` to OPFS Worker-only `createSyncAccessHandle` (`worker_only = true`, `satisfies_durable_on_ack = false`, IndexedDB `durability: "strict"`), `0x22 NetFetch` / `0x23 NetWs` (`ClosedEffects` + `FailClosedExternal`), and `0x10 LogFault` (`WRELA-V2-FAIL-TRACE\0`). |
| `0x3039_2FFF` | `WEB_DOM_CANVAS_SPEC_ROOT` | Balanced root combining all Web specification tables. |

## [`effect_launcher.mjs`](effect_launcher.mjs) Bridge Contract (`<= 150` nbnc LOC)

- **Zero npm dependencies, zero business logic, XSS-safe by construction:** Static ban on raw HTML sinks, dynamic evaluation, `javascript:` URIs, and `on*` attributes; all DOM creation and attribute mutation index exclusively into `SAFE_TAGS`, `SAFE_ATTRS`, and `SAFE_EVENTS`.
- **`DomPatch` binary frame wire format (`0x20`):** Packed sequence of little-endian ops until exact EOF (max `65,536` ops / `4 MiB`):
  - `0x01`: `u32 id`, `u8 tag_enum`
  - `0x02`: `u32 id`
  - `0x03`: `u32 parent_id`, `u32 child_id`
  - `0x04`: `u32 id`, `u32 utf8_len`, `utf8[utf8_len]` (assigned via `textContent`)
  - `0x05`: `u32 id`, `u8 attr_enum`, `u32 val_len`, `utf8[val_len]` (assigned via `setAttribute`)
  - `0x06`: `u32 id`, `u8 event_enum`, `u32 tag` (bound via `addEventListener`)
- **`WGFX` `<canvas>` frame (`0x21`):** Validates exact 36-byte header, magic `"WGFX"`, `dx + dw <= w`, `dy + dh <= h`, and `rgba_len == dw * dh * 4`, then submits via WebGPU `gpuQueue.writeTexture` (or 2D `ctx2d.putImageData` fallback).
- **Worker-only OPFS (`0x24` / `0x25`):** Enforces dedicated Web Worker execution and `createSyncAccessHandle()`, strict safe key charset (`^[A-Za-z0-9._-]{1,128}$`, rejecting `.` and `..`), and full write+`flush()` in `try/finally { close() }`. Honestly reflects `EvictableOriginStorage`: browser storage survives tab reload (`OriginReload`) but can be wiped by browser eviction (`OriginEvict`), so `DurableOnAck` requires either an authenticated remote commit or an explicit `BrowserLocalOnly` contract override.
- **`FailClosedExternal` (`0x10`):** Any malformed frame, out-of-range enum, main-thread OPFS call, or invalid `wrela_step` return halts the bridge (`halted = true`, zero further state mutations), appends a frozen fault record to `faultLog`, notifies `faultSink`, and throws `WrelaFailClosedError`.
- **Client-side `holw-seed.wasm`:** Built in `PR-65` Step 2 (`archive/compilers/targets/web/` + `scripts/build-kseed-wasm.sh`) from unmodified `core/seed/` (`<= 64 KiB` on disk, `324.29 MiB` `.bss`, `--max-memory=536870912`).
