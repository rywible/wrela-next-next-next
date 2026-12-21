// Wrela Category-2 Web Effect Launcher (Stage 6 PR-65, <= 150 nbnc LOC).
// Dumb fail-closed browser bridge: 6-op typed DomPatch (closed allowlists,
// textContent/setAttribute only), WGFX <canvas> scanout, Worker-only OPFS
// EvictableOriginStorage (createSyncAccessHandle), and FailClosedExternal log.

export const TARGET_ID_WEB = 0x0006;
export const EFF = Object.freeze({ LOG_FAULT: 0x10, DOM_PATCH: 0x20, CANVAS_PRESENT: 0x21, ORIGIN_PUT_FLUSH: 0x24, ORIGIN_GET: 0x25 });
export const SAFE_TAGS = Object.freeze(["div", "span", "p", "button", "input", "ul", "li", "table", "tr", "td", "th", "form", "label", "h1", "h2", "h3", "canvas"]);
export const SAFE_ATTRS = Object.freeze(["id", "class", "type", "value", "placeholder", "disabled", "aria-label", "role", "tabindex", "width", "height"]);
export const SAFE_EVENTS = Object.freeze(["click", "input", "change", "submit", "keydown", "keyup"]);
const MAX_DOM = 4_194_304, MAX_OPS = 65_536, MAX_WGFX = 67_108_864, MAX_OPFS = 16_777_216;
const KEY_RE = /^[A-Za-z0-9._-]{1,128}$/;

export class WrelaFailClosedError extends Error {
  constructor(rec) {
    super(`FailClosedExternal target=0x${rec.targetId.toString(16)} tag=0x${rec.reqTag.toString(16)} err=0x${rec.errCode.toString(16)}`);
    this.name = "WrelaFailClosedError";
    this.record = rec;
  }
}

export function createWebEffectLauncher(opts = {}) {
  const { doc = null, root = null, gpuCtx = null, gpuQueue = null, ctx2d = null } = opts;
  const { opfsDir = null, eventSink = null, faultSink = null, isWorker = null } = opts;
  const nodes = new Map([[0, root]]), faultLog = [], td = new TextDecoder("utf-8", { fatal: true });
  let halted = false, seq = 0;

  const fail = (reqTag, errCode, raw = new Uint8Array(0)) => {
    halted = true;
    const rec = Object.freeze({ targetId: TARGET_ID_WEB, seq: seq++, reqTag, errCode, rawLen: raw.byteLength, rawReply: new Uint8Array(raw) });
    faultLog.push(rec);
    if (faultSink) faultSink(rec);
    throw new WrelaFailClosedError(rec);
  };
  const check = (t) => { if (halted) fail(t, 0x01); };
  const u32 = (b, o) => new DataView(b.buffer, b.byteOffset, b.byteLength).getUint32(o, true);
  const utf8 = (t, e, sl) => { try { return td.decode(sl); } catch { fail(t, e, sl); } };

  const applyDomPatch = (buf) => {
    check(EFF.DOM_PATCH);
    if (!(buf instanceof Uint8Array) || buf.byteLength > MAX_DOM || !doc || !root) fail(EFF.DOM_PATCH, 0x10);
    let pos = 0, ops = 0;
    const r8 = () => (pos + 1 > buf.byteLength ? fail(EFF.DOM_PATCH, 0x12) : buf[pos++]);
    const r32 = () => { if (pos + 4 > buf.byteLength) fail(EFF.DOM_PATCH, 0x12); const v = u32(buf, pos); pos += 4; return v; };
    const rStr = (n) => { if (pos + n > buf.byteLength) fail(EFF.DOM_PATCH, 0x12); const s = buf.subarray(pos, pos + n); pos += n; return utf8(EFF.DOM_PATCH, 0x13, s); };
    const need = (id, err) => nodes.get(id) ?? fail(EFF.DOM_PATCH, err);
    while (pos < buf.byteLength) {
      if (++ops > MAX_OPS) fail(EFF.DOM_PATCH, 0x14);
      const op = r8();
      if (op === 0x01) {
        const id = r32(), t = r8();
        if (!id || nodes.has(id) || t >= SAFE_TAGS.length) fail(EFF.DOM_PATCH, 0x15);
        nodes.set(id, doc.createElement(SAFE_TAGS[t]));
      } else if (op === 0x02) {
        const id = r32();
        if (!id) fail(EFF.DOM_PATCH, 0x16);
        need(id, 0x16).remove(); nodes.delete(id);
      } else if (op === 0x03) {
        const pid = r32(), cid = r32();
        if (!cid || pid === cid) fail(EFF.DOM_PATCH, 0x17);
        need(pid, 0x17).appendChild(need(cid, 0x17));
      } else if (op === 0x04) {
        const id = r32(), len = r32();
        need(id, 0x18).textContent = rStr(len);
      } else if (op === 0x05) {
        const id = r32(), a = r8(), len = r32();
        if (a >= SAFE_ATTRS.length) fail(EFF.DOM_PATCH, 0x19);
        need(id, 0x19).setAttribute(SAFE_ATTRS[a], rStr(len));
      } else if (op === 0x06) {
        const id = r32(), ev = r8(), tag = r32();
        if (ev >= SAFE_EVENTS.length) fail(EFF.DOM_PATCH, 0x1a);
        need(id, 0x1a).addEventListener(SAFE_EVENTS[ev], () => { if (!halted && eventSink) eventSink(id, ev, tag); });
      } else fail(EFF.DOM_PATCH, 0x11, buf.subarray(pos - 1, pos));
    }
    return ops;
  };

  const presentWgfx = (buf) => {
    check(EFF.CANVAS_PRESENT);
    if (!(buf instanceof Uint8Array) || buf.byteLength < 36 || buf.byteLength > MAX_WGFX) fail(EFF.CANVAS_PRESENT, 0x20);
    if (buf[0] !== 0x57 || buf[1] !== 0x47 || buf[2] !== 0x46 || buf[3] !== 0x58) fail(EFF.CANVAS_PRESENT, 0x21, buf.subarray(0, 4));
    const fid = u32(buf, 4), w = u32(buf, 8), h = u32(buf, 12), dx = u32(buf, 16);
    const dy = u32(buf, 20), dw = u32(buf, 24), dh = u32(buf, 28), n = u32(buf, 32);
    if (!w || !h || w > 8192 || h > 8192 || !dw || !dh || dx + dw > w || dy + dh > h || n !== dw * dh * 4 || 36 + n !== buf.byteLength) fail(EFF.CANVAS_PRESENT, 0x22);
    const rgba = buf.subarray(36);
    if (gpuQueue && gpuCtx) gpuQueue.writeTexture({ texture: gpuCtx.getCurrentTexture(), origin: { x: dx, y: dy, z: 0 } }, rgba, { offset: 0, bytesPerRow: dw * 4, rowsPerImage: dh }, { width: dw, height: dh, depthOrArrayLayers: 1 });
    else if (ctx2d) ctx2d.putImageData(new ImageData(new Uint8ClampedArray(rgba), dw, dh), dx, dy);
    else fail(EFF.CANVAS_PRESENT, 0x23);
    return fid;
  };

  const openSync = async (tag, key, create) => {
    check(tag);
    const workerOk = isWorker === null ? typeof globalThis.document === "undefined" : Boolean(isWorker);
    if (!workerOk || !opfsDir) fail(tag, 0x31);
    if (typeof key !== "string" || key === "." || key === ".." || !KEY_RE.test(key)) fail(tag, 0x32);
    let fh;
    try { fh = await opfsDir.getFileHandle(key, create ? { create: true } : undefined); } catch (e) {
      if (!create && e && e.name === "NotFoundError") return null;
      fail(tag, 0x35);
    }
    if (typeof fh.createSyncAccessHandle !== "function") fail(tag, 0x34);
    return fh.createSyncAccessHandle();
  };

  const originPutFlush = async (key, data) => {
    if (!(data instanceof Uint8Array) || data.byteLength > MAX_OPFS) fail(EFF.ORIGIN_PUT_FLUSH, 0x33);
    const sh = await openSync(EFF.ORIGIN_PUT_FLUSH, key, true);
    try { sh.truncate(0); if (sh.write(data, { at: 0 }) !== data.byteLength) fail(EFF.ORIGIN_PUT_FLUSH, 0x38); sh.flush(); } finally { sh.close(); }
  };

  const originGet = async (key) => {
    const sh = await openSync(EFF.ORIGIN_GET, key, false);
    if (!sh) return null;
    try {
      const sz = sh.getSize(), out = sz <= MAX_OPFS ? new Uint8Array(sz) : fail(EFF.ORIGIN_GET, 0x36);
      if (sh.read(out, { at: 0 }) !== sz) fail(EFF.ORIGIN_GET, 0x37);
      return out;
    } finally { sh.close(); }
  };

  const execEffect = (tag, payload) => {
    if (tag === EFF.DOM_PATCH) return applyDomPatch(payload);
    if (tag === EFF.CANVAS_PRESENT) return presentWgfx(payload);
    if (tag === EFF.LOG_FAULT) {
      const b = payload instanceof Uint8Array ? payload : new Uint8Array(0);
      fail(EFF.LOG_FAULT, b.byteLength >= 4 ? u32(b, 0) : 0xff, b);
    }
    if (tag === EFF.ORIGIN_PUT_FLUSH || tag === EFF.ORIGIN_GET) {
      if (!(payload instanceof Uint8Array) || payload.byteLength < 4) fail(tag, 0x30);
      const klen = u32(payload, 0);
      if (4 + klen > payload.byteLength) fail(tag, 0x30);
      const key = utf8(tag, 0x32, payload.subarray(4, 4 + klen));
      return tag === EFF.ORIGIN_PUT_FLUSH ? originPutFlush(key, payload.subarray(4 + klen)) : originGet(key);
    }
    fail(tag, 0xfe, payload instanceof Uint8Array ? payload : new Uint8Array(0));
  };

  const stepWasm = (inst, input, outCap = 65536) => {
    check(0);
    const mem = inst?.exports?.memory, step = inst?.exports?.wrela_step;
    if (!(input instanceof Uint8Array) || !Number.isInteger(outCap) || outCap < 0) fail(0, 0x43);
    if (!(mem instanceof WebAssembly.Memory) || typeof step !== "function") fail(0, 0x40);
    const u8 = new Uint8Array(mem.buffer), inPtr = 1024, outPtr = inPtr + input.byteLength;
    if (outPtr + outCap > u8.byteLength) fail(0, 0x41);
    u8.set(input, inPtr);
    const outLen = step(inPtr, input.byteLength, outPtr, outCap);
    if (!Number.isInteger(outLen) || outLen < 0 || outLen > outCap) fail(0, 0x42);
    const out = new Uint8Array(mem.buffer, outPtr, outLen).slice();
    return out.byteLength > 0 ? execEffect(out[0], out.subarray(1)) : null;
  };

  return Object.freeze({
    applyDomPatch, presentWgfx, originPutFlush, originGet, execEffect, stepWasm,
    get halted() { return halted; }, get faultLog() { return faultLog.slice(); },
  });
}
