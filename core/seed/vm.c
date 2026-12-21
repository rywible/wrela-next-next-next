#include "core.h"
#include <string.h>

uint16_t le_rd16(const uint8_t *p) { return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8u)); }
uint32_t le_rd32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8u) | ((uint32_t)p[2] << 16u) | ((uint32_t)p[3] << 24u);
}
uint64_t le_rd64(const uint8_t *p) { return (uint64_t)le_rd32(p) | ((uint64_t)le_rd32(p + 4u) << 32u); }
void le_wr16(uint8_t *p, uint16_t v) { p[0] = (uint8_t)(v & 0xFFu); p[1] = (uint8_t)(v >> 8u); }
void le_wr32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu); p[1] = (uint8_t)((v >> 8u) & 0xFFu);
    p[2] = (uint8_t)((v >> 16u) & 0xFFu); p[3] = (uint8_t)(v >> 24u);
}
void le_wr64(uint8_t *p, uint64_t v) { le_wr32(p, (uint32_t)(v & 0xFFFFFFFFu)); le_wr32(p + 4u, (uint32_t)(v >> 32u)); }

static uint32_t vm_ret(VmOut *out, uint32_t st, uint32_t trap, uint32_t pc, uint64_t used) {
    out->status = st; out->trap = trap; out->pc = pc; out->pad = 0u; out->fuel_used = used;
    return st;
}

uint32_t vm_run(const uint8_t *code, uint32_t n_instrs, uint8_t *mem, uint32_t ro_end,
                uint64_t fuel, uint32_t *mem_hi, VmOut *out) {
    uint64_t regs[16], fl = fuel, used = 0u;
    uint32_t pc = 0u;
    memset(regs, 0, sizeof(regs));
    if (ro_end > MAX_CHK_ENV) return vm_ret(out, VM_TRAP, TRAP_MEM_OOB, 0u, 0u);
    for (;;) {
        uint8_t op, dst, a, b; uint32_t imm16;
        if (fl == 0u) return vm_ret(out, VM_OOF, TRAP_NONE, pc, used);
        if (pc >= n_instrs) return vm_ret(out, VM_TRAP, TRAP_PC, pc, used);
        fl--; used++;
        op = code[4u * pc]; dst = code[4u * pc + 1u]; a = code[4u * pc + 2u]; b = code[4u * pc + 3u];
        imm16 = (uint32_t)a | ((uint32_t)b << 8u);
        if (op >= 23u) return vm_ret(out, VM_TRAP, TRAP_BAD_OP, pc, used);
        if (op == 0u) {
            uint32_t reg = (uint32_t)(dst & 15u), sh = (uint32_t)((dst >> 4u) & 3u) * 16u;
            uint64_t v = (uint64_t)imm16 << sh;
            if (dst & 0x80u) return vm_ret(out, VM_TRAP, TRAP_BAD_FIELD, pc, used);
            regs[reg] = (dst & 0x40u) ? ((regs[reg] & ~((uint64_t)0xFFFFu << sh)) | v) : v;
            pc++;
        } else if (op == 1u) {
            if (dst >= 16u || a >= 16u || b != 0u) return vm_ret(out, VM_TRAP, TRAP_BAD_FIELD, pc, used);
            regs[dst] = regs[a]; pc++;
        } else if (op <= 13u) {
            uint64_t x, y;
            if (dst >= 16u || a >= 16u || b >= 16u) return vm_ret(out, VM_TRAP, TRAP_BAD_FIELD, pc, used);
            x = regs[a]; y = regs[b];
            if (op == 2u) regs[dst] = x + y;
            else if (op == 3u) regs[dst] = x - y;
            else if (op == 4u) regs[dst] = x * y;
            else if (op == 5u) { if (y == 0u) return vm_ret(out, VM_TRAP, TRAP_DIV_ZERO, pc, used); regs[dst] = x / y; }
            else if (op == 6u) { if (y == 0u) return vm_ret(out, VM_TRAP, TRAP_DIV_ZERO, pc, used); regs[dst] = x % y; }
            else if (op == 7u) regs[dst] = x & y;
            else if (op == 8u) regs[dst] = x | y;
            else if (op == 9u) regs[dst] = x ^ y;
            else if (op == 10u) regs[dst] = x << (y & 63u);
            else if (op == 11u) regs[dst] = x >> (y & 63u);
            else if (op == 12u) regs[dst] = (x == y) ? 1u : 0u;
            else regs[dst] = (x < y) ? 1u : 0u;
            pc++;
        } else if (op <= 19u) {
            uint32_t w = (op == 14u || op == 17u) ? 1u : ((op == 15u || op == 18u) ? 4u : 8u), ea;
            if (dst >= 16u || a >= 16u) return vm_ret(out, VM_TRAP, TRAP_BAD_FIELD, pc, used);
            if (regs[a] > (uint64_t)(VM_MEM_BYTES - w - (uint32_t)b)) return vm_ret(out, VM_TRAP, TRAP_MEM_OOB, pc, used);
            ea = (uint32_t)regs[a] + (uint32_t)b;
            if (op >= 17u && ea < ro_end) return vm_ret(out, VM_TRAP, TRAP_RO_WRITE, pc, used);
            if (op == 14u) regs[dst] = (uint64_t)mem[ea];
            else if (op == 15u) regs[dst] = (uint64_t)le_rd32(mem + ea);
            else if (op == 16u) regs[dst] = le_rd64(mem + ea);
            else {
                if (op == 17u) mem[ea] = (uint8_t)regs[dst];
                else if (op == 18u) le_wr32(mem + ea, (uint32_t)regs[dst]);
                else le_wr64(mem + ea, regs[dst]);
                if (ea + w > *mem_hi) *mem_hi = ea + w;
            }
            pc++;
        } else if (op == 20u) {
            if (dst >= 16u) return vm_ret(out, VM_TRAP, TRAP_BAD_FIELD, pc, used);
            pc = (regs[dst] == 0u) ? imm16 : (pc + 1u);
        } else if (op == 21u) {
            if (dst != 0u) return vm_ret(out, VM_TRAP, TRAP_BAD_FIELD, pc, used);
            pc = imm16;
        } else {
            if (dst > 2u || a != 0u || b != 0u) return vm_ret(out, VM_TRAP, TRAP_BAD_FIELD, pc, used);
            return vm_ret(out, (uint32_t)dst, TRAP_NONE, pc, used);
        }
    }
}
