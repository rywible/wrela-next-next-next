/-
  Stage 4 PR-51 Shard 2: Independent Lean 4.37.1 verification of `core/seed/hash.c`
  (Lock 1 `.audit/m2_locked_abi_spec.md` §5.7 Obligation (b)).

  This module models and proves equivalence between:
  1. Pure mathematical specifications:
     - FIPS 180-4 SHA-512 (`sha512_spec`)
     - FIPS 202 SHA3-512 (`sha3_512_spec`, `Keccak-f[1600]`, rate 72, pad `0x06`/`0x86`)
     - Dual-family domain-separated `hv2_spec(tag, msg) = sha512(tag ++ msg) ++ sha3_512(tag ++ msg)`
  2. Exact streaming state-machine mirror of `core/seed/hash.c`:
     - `Sha512Ctx`, `sha512_init`, `sha512_update`, `sha512_final`
     - `keccak_f1600_c` (fused 24-step `rho+pi` cycle loop + 7-bit LFSR `0x71` round constants)
     - `Sha3Ctx`, `sha3_init`, `sha3_update`, `sha3_final`
     - `Hv2Ctx`, `hv2_init`, `hv2_update`, `hv2_final`, `hv2_hash`

  All theorems are machine-checked by the Lean 4 kernel with zero holes and standard
  foundations only (verified by explicit `#print axioms` commands at the end of this file).
-/

namespace SeedProofs.Hash

/-! ## Section 1: Bitwise and Byte-Encoding Primitives -/

/-- 64-bit right rotation matching `ROR64(x, r)` in `core/seed/hash.c` (`1 ≤ r ≤ 63`). -/
def ror64 (x r : UInt64) : UInt64 :=
  (x >>> r) ||| (x <<< (64 - r))

/-- 64-bit left rotation matching `ROL64(v, r)` in `core/seed/hash.c` (`1 ≤ r ≤ 63`). -/
def rol64 (v r : UInt64) : UInt64 :=
  (v <<< r) ||| (v >>> (64 - r))

/-- Total 64-bit left rotation used by FIPS 202 `rho` (handles `r = 0` explicitly). -/
def rol64Total (v : UInt64) (r : Nat) : UInt64 :=
  let s := r % 64
  if s == 0 then v else rol64 v (UInt64.ofNat s)

theorem rol64Total_eq_rol64 (v : UInt64) (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ 63) :
    rol64Total v r = rol64 v (UInt64.ofNat r) := by
  unfold rol64Total
  have hmod : r % 64 = r := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hne : (r == 0) = false := by
    cases r with
    | zero => omega
    | succ _ => rfl
  simp [hne]

/-- Big-endian 64-bit decode matching `rd_be64` in `core/seed/hash.c`. -/
def rd_be64_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) ||| (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
  (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) ||| (b6.toUInt64 <<< 8)  |||  b7.toUInt64

def rd_be64_at (bs : List UInt8) (off : Nat) : UInt64 :=
  rd_be64_bytes
    (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
    (bs.getD (off + 4) 0) (bs.getD (off + 5) 0) (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)

/-- Little-endian 64-bit decode matching `rd_le64_h` in `core/seed/hash.c`. -/
def rd_le64_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
   b0.toUInt64         ||| (b1.toUInt64 <<< 8)  ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

def rd_le64_at (bs : List UInt8) (off : Nat) : UInt64 :=
  rd_le64_bytes
    (bs.getD off 0) (bs.getD (off + 1) 0) (bs.getD (off + 2) 0) (bs.getD (off + 3) 0)
    (bs.getD (off + 4) 0) (bs.getD (off + 5) 0) (bs.getD (off + 6) 0) (bs.getD (off + 7) 0)

/-- Big-endian 64-bit encode matching `wr_be64` in `core/seed/hash.c`. -/
def wr_be64 (v : UInt64) : List UInt8 :=
  [ (v >>> 56).toUInt8, (v >>> 48).toUInt8, (v >>> 40).toUInt8, (v >>> 32).toUInt8,
    (v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8,   v.toUInt8 ]

/-- Little-endian 64-bit encode matching `sha3_512_final` byte extraction in `core/seed/hash.c`. -/
def wr_le64 (v : UInt64) : List UInt8 :=
  [  v.toUInt8,         (v >>> 8).toUInt8,  (v >>> 16).toUInt8, (v >>> 24).toUInt8,
    (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8 ]

theorem wr_be64_length (v : UInt64) : (wr_be64 v).length = 8 := rfl

theorem wr_le64_length (v : UInt64) : (wr_le64 v).length = 8 := rfl

/-- Helper: bit `i` of `(b.toUInt64 <<< k)` is `false` outside `[k, k+8)`. -/
private theorem byte_shift_getLsbD (b : UInt8) (k : Nat) (hk : k < 64) (i : Nat) :
    ((b.toUInt64 <<< UInt64.ofNat k).toBitVec.getLsbD i) =
      (decide (i < 64) && !decide (i < k) && decide (i - k < 8) && b.toBitVec.getLsbD (i - k)) := by
  have hk_bv : ((UInt64.ofNat k).toBitVec % 64).toNat = k := by
    simp
    omega
  rw [UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
  have hsh : (BitVec.setWidth 64 b.toBitVec <<< ((UInt64.ofNat k).toBitVec % 64)) =
      (BitVec.setWidth 64 b.toBitVec <<< k) := by
    rw [BitVec.shiftLeft_eq', hk_bv]
  rw [hsh, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · by_cases hik : i < k
    · simp [h64, hik]
    · by_cases h8 : i - k < 8
      · have hlt : i - k < 64 := by omega
        simp [h64, hik, h8, hlt]
      · have hge : ¬(i - k < 8) := h8
        have hfalse : b.toBitVec.getLsbD (i - k) = false :=
          BitVec.getLsbD_of_ge b.toBitVec (i - k) (by omega)
        simp [h64, hik, hge, hfalse]
  · simp [h64]

/-- Disjoint 8-bit lanes: sequential byte-by-byte XOR into a 64-bit word equals
    a single XOR with the little-endian packed 64-bit word `rd_le64_bytes`. -/
theorem xor_8bytes_eq_rd_le64 (w : UInt64) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((((((((w ^^^ (b0.toUInt64 <<< 0)) ^^^ (b1.toUInt64 <<< 8)) ^^^ (b2.toUInt64 <<< 16))
      ^^^ (b3.toUInt64 <<< 24)) ^^^ (b4.toUInt64 <<< 32)) ^^^ (b5.toUInt64 <<< 40))
      ^^^ (b6.toUInt64 <<< 48)) ^^^ (b7.toUInt64 <<< 56))
    = w ^^^ rd_le64_bytes b0 b1 b2 b3 b4 b5 b6 b7 := by
  have h0 : b0.toUInt64 <<< 0 = b0.toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := byte_shift_getLsbD b0 0 (by omega) i
    change (b0.toUInt64 <<< 0).toBitVec.getLsbD i = _ at hb
    rw [hb, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · simp [hi, h8]
    · have hf : b0.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge b0.toBitVec i (by omega)
      simp [hi, h8, hf]
  have hbytes :
      (((((((b0.toUInt64 ^^^ (b1.toUInt64 <<< 8)) ^^^ (b2.toUInt64 <<< 16))
        ^^^ (b3.toUInt64 <<< 24)) ^^^ (b4.toUInt64 <<< 32)) ^^^ (b5.toUInt64 <<< 40))
        ^^^ (b6.toUInt64 <<< 48)) ^^^ (b7.toUInt64 <<< 56))
      = rd_le64_bytes b0 b1 b2 b3 b4 b5 b6 b7 := by
    unfold rd_le64_bytes
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_or, BitVec.getLsbD_xor, BitVec.getLsbD_or]
    have e0 : b0.toUInt64.toBitVec.getLsbD i = (decide (i < 8) && b0.toBitVec.getLsbD i) := by
      rw [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
      by_cases h8 : i < 8
      · simp [hi, h8]
      · have hf : b0.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge b0.toBitVec i (by omega)
        simp [hi, h8, hf]
    have e1 : (b1.toUInt64 <<< 8).toBitVec.getLsbD i = _ := byte_shift_getLsbD b1 8 (by omega) i
    have e2 : (b2.toUInt64 <<< 16).toBitVec.getLsbD i = _ := byte_shift_getLsbD b2 16 (by omega) i
    have e3 : (b3.toUInt64 <<< 24).toBitVec.getLsbD i = _ := byte_shift_getLsbD b3 24 (by omega) i
    have e4 : (b4.toUInt64 <<< 32).toBitVec.getLsbD i = _ := byte_shift_getLsbD b4 32 (by omega) i
    have e5 : (b5.toUInt64 <<< 40).toBitVec.getLsbD i = _ := byte_shift_getLsbD b5 40 (by omega) i
    have e6 : (b6.toUInt64 <<< 48).toBitVec.getLsbD i = _ := byte_shift_getLsbD b6 48 (by omega) i
    have e7 : (b7.toUInt64 <<< 56).toBitVec.getLsbD i = _ := byte_shift_getLsbD b7 56 (by omega) i
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    by_cases c0 : i < 8
    · have : ¬(i < 8 → False) := fun f => f c0
      simp [hi, c0, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
            show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
    · by_cases c1 : i < 16
      · simp [hi, c0, c1, show i - 8 < 8 by omega, show i < 24 by omega, show i < 32 by omega,
              show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
      · by_cases c2 : i < 24
        · simp [hi, c0, c1, c2, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
                show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
        · by_cases c3 : i < 32
          · simp [hi, c0, c1, c2, c3, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                  show i - 24 < 8 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
          · by_cases c4 : i < 40
            · simp [hi, c0, c1, c2, c3, c4, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                    show ¬(i - 24 < 8) by omega, show i - 32 < 8 by omega, show i < 48 by omega, show i < 56 by omega]
            · by_cases c5 : i < 48
              · simp [hi, c0, c1, c2, c3, c4, c5, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show i - 40 < 8 by omega, show i < 56 by omega]
              · by_cases c6 : i < 56
                · simp [hi, c0, c1, c2, c3, c4, c5, c6, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
                        show i - 48 < 8 by omega]
                · simp [hi, c0, c1, c2, c3, c4, c5, c6, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
                        show ¬(i - 48 < 8) by omega, show i - 56 < 8 by omega]
  rw [h0]
  rw [← hbytes]
  simp only [UInt64.xor_assoc]

/-- SHA3-512 71-byte single-byte padding identity: XORing `0x06` then `0x80` at byte 71 equals XORing `0x86`. -/
theorem xor_0x06_0x80_eq_0x86 (w : UInt64) :
    (w ^^^ ((0x06 : UInt8).toUInt64 <<< 56)) ^^^ ((0x80 : UInt8).toUInt64 <<< 56) =
    w ^^^ ((0x86 : UInt8).toUInt64 <<< 56) := by
  rw [UInt64.xor_assoc]
  rfl

/-- Exact 128-bit bit-length encoding from `uint64_t nb` in `sha512_final`:
    for all `n < 2^64`, `nb >>> 61 = (8 * n) / 2^64` and `nb <<< 3 = (8 * n) % 2^64`. -/
theorem sha512_bitlen_hi_eq (n : Nat) (hn : n < 2 ^ 64) :
    (UInt64.ofNat n >>> 61) = UInt64.ofNat ((8 * n) / 2 ^ 64) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight]
  have h1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt hn
  have h61 : (61 : UInt64).toNat % 64 = 61 := rfl
  have hof1 : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by simp
  have hof2 : (UInt64.ofNat ((8 * n) / 2 ^ 64)).toNat = ((8 * n) / 2 ^ 64) % 2 ^ 64 := by simp
  rw [hof1, hof2, h1, h61, Nat.shiftRight_eq_div_pow]
  have hdiv : (8 * n) / 2 ^ 64 = n / 2 ^ 61 := by
    have : (2 ^ 64 : Nat) = 8 * 2 ^ 61 := by decide
    rw [this, Nat.mul_div_mul_left _ _ (by decide)]
  rw [hdiv]
  have hlt : n / 2 ^ 61 < 2 ^ 64 := by omega
  exact (Nat.mod_eq_of_lt hlt).symm

theorem sha512_bitlen_lo_eq (n : Nat) (hn : n < 2 ^ 64) :
    (UInt64.ofNat n <<< 3) = UInt64.ofNat ((8 * n) % 2 ^ 64) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft]
  have h1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt hn
  have h3 : (3 : UInt64).toNat % 64 = 3 := rfl
  have hof1 : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by simp
  have hof2 : (UInt64.ofNat ((8 * n) % 2 ^ 64)).toNat = ((8 * n) % 2 ^ 64) % 2 ^ 64 := by simp
  rw [hof1, hof2, h1, h3, Nat.shiftLeft_eq]
  have hmod : (8 * n) % 2 ^ 64 % 2 ^ 64 = (8 * n) % 2 ^ 64 := Nat.mod_mod _ _
  rw [hmod]
  congr 1
  omega

/-! ## Section 2: FIPS 180-4 SHA-512 Pure Mathematical Specification -/

/-- 8-word SHA-512 chaining state (`uint64_t h[8]`). -/
structure Sha512State where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64
deriving DecidableEq, Repr

/-- FIPS 180-4 §5.3.5 initial hash values (`SHA512_H0[8]` in `core/seed/hash.c`). -/
def SHA512_H0 : Sha512State :=
  { h0 := 0x6a09e667f3bcc908
    h1 := 0xbb67ae8584caa73b
    h2 := 0x3c6ef372fe94f82b
    h3 := 0xa54ff53a5f1d36f1
    h4 := 0x510e527fade682d1
    h5 := 0x9b05688c2b3e6c1f
    h6 := 0x1f83d9abfb41bd6b
    h7 := 0x5be0cd19137e2179 }

/-- FIPS 180-4 §4.2.3 round constants (`SHA512_K[80]` in `core/seed/hash.c`). -/
def SHA512_K : List UInt64 :=
  [ 0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817 ]

theorem SHA512_K_length : SHA512_K.length = 80 := rfl

/-- FIPS 180-4 §4.1.3 SHA-512 logical functions. -/
def sha512_ch (x y z : UInt64) : UInt64 := (x &&& y) ^^^ ((~~~x) &&& z)
def sha512_maj (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def sha512_S0 (x : UInt64) : UInt64 := ror64 x 28 ^^^ ror64 x 34 ^^^ ror64 x 39
def sha512_S1 (x : UInt64) : UInt64 := ror64 x 14 ^^^ ror64 x 18 ^^^ ror64 x 41
def sha512_s0 (x : UInt64) : UInt64 := ror64 x 1  ^^^ ror64 x 8  ^^^ (x >>> 7)
def sha512_s1 (x : UInt64) : UInt64 := ror64 x 19 ^^^ ror64 x 61 ^^^ (x >>> 6)

/-- 16-word sliding window for O(1)-per-round message schedule expansion. -/
structure Sha512Win where
  w0  : UInt64
  w1  : UInt64
  w2  : UInt64
  w3  : UInt64
  w4  : UInt64
  w5  : UInt64
  w6  : UInt64
  w7  : UInt64
  w8  : UInt64
  w9  : UInt64
  w10 : UInt64
  w11 : UInt64
  w12 : UInt64
  w13 : UInt64
  w14 : UInt64
  w15 : UInt64
deriving DecidableEq, Repr

def Sha512Win.toList (win : Sha512Win) : List UInt64 :=
  [ win.w0, win.w1, win.w2, win.w3, win.w4, win.w5, win.w6, win.w7,
    win.w8, win.w9, win.w10, win.w11, win.w12, win.w13, win.w14, win.w15 ]

def Sha512Win.nextWord (win : Sha512Win) : UInt64 :=
  win.w0 + sha512_s0 win.w1 + win.w9 + sha512_s1 win.w14

def Sha512Win.step (win : Sha512Win) : UInt64 × Sha512Win :=
  let wNew := win.nextWord
  (wNew,
    { w0 := win.w1, w1 := win.w2, w2 := win.w3, w3 := win.w4,
      w4 := win.w5, w5 := win.w6, w6 := win.w7, w7 := win.w8,
      w8 := win.w9, w9 := win.w10, w10 := win.w11, w11 := win.w12,
      w12 := win.w13, w13 := win.w14, w14 := win.w15, w15 := wNew })

def rd_be64_pop : List UInt8 → UInt64 × List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      (rd_be64_bytes b0 b1 b2 b3 b4 b5 b6 b7, rest)
  | xs => (rd_be64_at xs 0, [])

def parse16Be64 (blk : List UInt8) : Sha512Win :=
  let (w0,  r0)  := rd_be64_pop blk
  let (w1,  r1)  := rd_be64_pop r0
  let (w2,  r2)  := rd_be64_pop r1
  let (w3,  r3)  := rd_be64_pop r2
  let (w4,  r4)  := rd_be64_pop r3
  let (w5,  r5)  := rd_be64_pop r4
  let (w6,  r6)  := rd_be64_pop r5
  let (w7,  r7)  := rd_be64_pop r6
  let (w8,  r8)  := rd_be64_pop r7
  let (w9,  r9)  := rd_be64_pop r8
  let (w10, r10) := rd_be64_pop r9
  let (w11, r11) := rd_be64_pop r10
  let (w12, r12) := rd_be64_pop r11
  let (w13, r13) := rd_be64_pop r12
  let (w14, r14) := rd_be64_pop r13
  let (w15, _)   := rd_be64_pop r14
  { w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 }

def sha512_schedule_tail : Nat → Sha512Win → List UInt64
  | 0, _ => []
  | k + 1, win =>
    let (wNew, win') := win.step
    wNew :: sha512_schedule_tail k win'

/-- FIPS 180-4 §6.4.2 step 1: 80-word message schedule `W[0..79]`. -/
def sha512_schedule (blk : List UInt8) : List UInt64 :=
  let win := parse16Be64 blk
  win.toList ++ sha512_schedule_tail 64 win

theorem sha512_schedule_tail_length (n : Nat) (win : Sha512Win) :
    (sha512_schedule_tail n win).length = n := by
  induction n generalizing win with
  | zero => rfl
  | succ k ih => simp [sha512_schedule_tail, ih]

theorem sha512_schedule_length (blk : List UInt8) : (sha512_schedule blk).length = 80 := by
  simp [sha512_schedule, Sha512Win.toList, sha512_schedule_tail_length]

/-- Every word `W[i]` for `16 ≤ i < 80` satisfies the exact FIPS 180-4 recurrence
    `W[i] = W[i-16] + s0(W[i-15]) + W[i-7] + s1(W[i-2])`. -/
private theorem sha512_schedule_aux_recurrence (n : Nat) (win : Sha512Win) (k : Nat) (hk : k < n) :
    let ws := win.toList ++ sha512_schedule_tail n win
    ws.getD (k + 16) 0 =
      ws.getD k 0 + sha512_s0 (ws.getD (k + 1) 0) + ws.getD (k + 9) 0 + sha512_s1 (ws.getD (k + 14) 0) := by
  induction n generalizing win k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      simp [Sha512Win.toList, sha512_schedule_tail, Sha512Win.step, Sha512Win.nextWord]
    | succ k' =>
      have hwin_eq :
          win.toList ++ sha512_schedule_tail (m + 1) win =
          win.w0 :: (win.step.2.toList ++ sha512_schedule_tail m win.step.2) := by
        simp [Sha512Win.toList, sha512_schedule_tail, Sha512Win.step]
      have hspec := ih win.step.2 k' (by omega)
      simp only [hwin_eq]
      exact hspec

theorem sha512_schedule_recurrence (blk : List UInt8) (i : Nat) (hlo : 16 ≤ i) (hhi : i < 80) :
    let ws := sha512_schedule blk
    ws.getD i 0 =
      ws.getD (i - 16) 0 + sha512_s0 (ws.getD (i - 15) 0) +
      ws.getD (i - 7) 0 + sha512_s1 (ws.getD (i - 2) 0) := by
  have hk := sha512_schedule_aux_recurrence 64 (parse16Be64 blk) (i - 16) (by omega)
  have e0 : i - 16 + 16 = i := by omega
  have e1 : i - 16 + 1 = i - 15 := by omega
  have e9 : i - 16 + 9 = i - 7 := by omega
  have e14 : i - 16 + 14 = i - 2 := by omega
  simpa [sha512_schedule, e0, e1, e9, e14] using hk

/-- Single SHA-512 round matching `core/seed/hash.c` lines 55-61. -/
def sha512_round (st : Sha512State) (kw : UInt64 × UInt64) : Sha512State :=
  let (k, w) := kw
  let s1 := sha512_S1 st.h4
  let ch := sha512_ch st.h4 st.h5 st.h6
  let t1 := st.h7 + s1 + ch + k + w
  let s0 := sha512_S0 st.h0
  let maj := sha512_maj st.h0 st.h1 st.h2
  let t2 := s0 + maj
  { h0 := t1 + t2
    h1 := st.h0
    h2 := st.h1
    h3 := st.h2
    h4 := st.h3 + t1
    h5 := st.h4
    h6 := st.h5
    h7 := st.h6 }

/-- FIPS 180-4 §6.4.2 block compression matching `sha512_compress` in `core/seed/hash.c`. -/
def sha512_compress (h : Sha512State) (blk : List UInt8) : Sha512State :=
  let w := sha512_schedule blk
  let r := (SHA512_K.zip w).foldl sha512_round h
  { h0 := h.h0 + r.h0
    h1 := h.h1 + r.h1
    h2 := h.h2 + r.h2
    h3 := h.h3 + r.h3
    h4 := h.h4 + r.h4
    h5 := h.h5 + r.h5
    h6 := h.h6 + r.h6
    h7 := h.h7 + r.h7 }

/-- Serialize `Sha512State` to 64 big-endian bytes matching `for (i = 0; i < 8; i++) wr_be64(out + 8*i, c->h[i])`. -/
def sha512_state_to_bytes (h : Sha512State) : List UInt8 :=
  wr_be64 h.h0 ++ wr_be64 h.h1 ++ wr_be64 h.h2 ++ wr_be64 h.h3 ++
  wr_be64 h.h4 ++ wr_be64 h.h5 ++ wr_be64 h.h6 ++ wr_be64 h.h7

theorem sha512_state_to_bytes_length (h : Sha512State) : (sha512_state_to_bytes h).length = 64 := rfl

/-- Structurally recursive 128-byte block consumption (fully kernel-reducible). -/
def sha512_consume_blocks_go : Nat → Sha512State → List UInt8 → Sha512State × List UInt8
  | 0, h, xs => (h, xs)
  | fuel + 1, h, xs =>
    if xs.length < 128 then
      (h, xs)
    else
      sha512_consume_blocks_go fuel (sha512_compress h (xs.take 128)) (xs.drop 128)

/-- Canonical 128-byte block consumption returning updated chaining state and `< 128` byte tail. -/
def sha512_consume_blocks (h : Sha512State) (xs : List UInt8) : Sha512State × List UInt8 :=
  sha512_consume_blocks_go (xs.length / 128 + 1) h xs

theorem sha512_consume_blocks_lt (h : Sha512State) (xs : List UInt8) (hlt : xs.length < 128) :
    sha512_consume_blocks h xs = (h, xs) := by
  unfold sha512_consume_blocks sha512_consume_blocks_go
  simp [hlt]

theorem sha512_consume_blocks_ge (h : Sha512State) (xs : List UInt8) (hge : 128 ≤ xs.length) :
    sha512_consume_blocks h xs =
      sha512_consume_blocks (sha512_compress h (xs.take 128)) (xs.drop 128) := by
  unfold sha512_consume_blocks
  have hnot : ¬(xs.length < 128) := by omega
  have hdiv : xs.length / 128 = (xs.drop 128).length / 128 + 1 := by
    simp [List.length_drop]; omega
  simp only [sha512_consume_blocks_go, hnot, ↓reduceIte, hdiv]

theorem sha512_consume_blocks_block (h : Sha512State) (blk rest : List UInt8) (hblk : blk.length = 128) :
    sha512_consume_blocks h (blk ++ rest) =
      sha512_consume_blocks (sha512_compress h blk) rest := by
  have hge : 128 ≤ (blk ++ rest).length := by simp [hblk]
  rw [sha512_consume_blocks_ge h (blk ++ rest) hge]
  have htake : (blk ++ rest).take 128 = blk := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (blk ++ rest).drop 128 = rest := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  rw [htake, hdrop]

private theorem sha512_consume_blocks_rem_lt_aux (n : Nat) :
    ∀ (h : Sha512State) (xs : List UInt8), xs.length / 128 = n →
      (sha512_consume_blocks h xs).2.length < 128 := by
  induction n with
  | zero =>
    intro h xs hdiv
    have hlt : xs.length < 128 := by omega
    rw [sha512_consume_blocks_lt h xs hlt]
    exact hlt
  | succ k ih =>
    intro h xs hdiv
    have hge : 128 ≤ xs.length := by omega
    rw [sha512_consume_blocks_ge h xs hge]
    exact ih _ _ (by simp [List.length_drop]; omega)

theorem sha512_consume_blocks_rem_lt (h : Sha512State) (xs : List UInt8) :
    (sha512_consume_blocks h xs).2.length < 128 :=
  sha512_consume_blocks_rem_lt_aux (xs.length / 128) h xs rfl

private theorem sha512_consume_blocks_rem_mod_aux (n : Nat) :
    ∀ (h : Sha512State) (xs : List UInt8), xs.length / 128 = n →
      (sha512_consume_blocks h xs).2.length = xs.length % 128 := by
  induction n with
  | zero =>
    intro h xs hdiv
    have hlt : xs.length < 128 := by omega
    rw [sha512_consume_blocks_lt h xs hlt]
    exact (Nat.mod_eq_of_lt hlt).symm
  | succ k ih =>
    intro h xs hdiv
    have hge : 128 ≤ xs.length := by omega
    rw [sha512_consume_blocks_ge h xs hge]
    rw [ih _ _ (by simp [List.length_drop]; omega)]
    simp [List.length_drop]
    omega

theorem sha512_consume_blocks_rem_mod (h : Sha512State) (xs : List UInt8) :
    (sha512_consume_blocks h xs).2.length = xs.length % 128 :=
  sha512_consume_blocks_rem_mod_aux (xs.length / 128) h xs rfl

private theorem sha512_consume_blocks_append_aux (n : Nat) :
    ∀ (h : Sha512State) (xs ys : List UInt8), xs.length / 128 = n →
      let r := sha512_consume_blocks h xs
      sha512_consume_blocks r.1 (r.2 ++ ys) = sha512_consume_blocks h (xs ++ ys) := by
  induction n with
  | zero =>
    intro h xs ys hdiv
    have hlt : xs.length < 128 := by omega
    simp [sha512_consume_blocks_lt h xs hlt]
  | succ k ih =>
    intro h xs ys hdiv
    have hge : 128 ≤ xs.length := by omega
    have hsplit : xs.take 128 ++ xs.drop 128 = xs := List.take_append_drop 128 xs
    have htlen : (xs.take 128).length = 128 := by simp [List.length_take]; omega
    dsimp only
    rw [sha512_consume_blocks_ge h xs hge]
    have hih := ih (sha512_compress h (xs.take 128)) (xs.drop 128) ys (by simp [List.length_drop]; omega)
    dsimp only at hih
    calc
      sha512_consume_blocks
          (sha512_consume_blocks (sha512_compress h (xs.take 128)) (xs.drop 128)).1
          ((sha512_consume_blocks (sha512_compress h (xs.take 128)) (xs.drop 128)).2 ++ ys)
        = sha512_consume_blocks (sha512_compress h (xs.take 128)) (xs.drop 128 ++ ys) := hih
      _ = sha512_consume_blocks h (xs.take 128 ++ (xs.drop 128 ++ ys)) :=
          (sha512_consume_blocks_block h (xs.take 128) (xs.drop 128 ++ ys) htlen).symm
      _ = sha512_consume_blocks h ((xs.take 128 ++ xs.drop 128) ++ ys) := by
          rw [List.append_assoc]
      _ = sha512_consume_blocks h (xs ++ ys) := by
          rw [hsplit]

/-- Monoid / concatenation law for 128-byte SHA-512 block consumption. -/
theorem sha512_consume_blocks_append (h : Sha512State) (xs ys : List UInt8) :
    let r := sha512_consume_blocks h xs
    sha512_consume_blocks r.1 (r.2 ++ ys) = sha512_consume_blocks h (xs ++ ys) :=
  sha512_consume_blocks_append_aux (xs.length / 128) h xs ys rfl

/-- Pure FIPS 180-4 §5.1.2 padding with exact 128-bit big-endian bit-length `8 * msg.length`. -/
def sha512_pad_suffix (len : Nat) : List UInt8 :=
  let zeroCount := (239 - len % 128) % 128
  let bitLen := 8 * len
  let hi := UInt64.ofNat (bitLen / 2 ^ 64)
  let lo := UInt64.ofNat (bitLen % 2 ^ 64)
  [0x80] ++ List.replicate zeroCount 0 ++ wr_be64 hi ++ wr_be64 lo

def sha512_pad (msg : List UInt8) : List UInt8 :=
  msg ++ sha512_pad_suffix msg.length

/-- Padding suffix using `uint64_t`-width byte counter (`nb = UInt64.ofNat len`), matching `hash.c`. -/
def sha512_pad_suffix_u64 (len : Nat) : List UInt8 :=
  let zeroCount := (239 - len % 128) % 128
  let nb := UInt64.ofNat len
  let hi := nb >>> 61
  let lo := nb <<< 3
  [0x80] ++ List.replicate zeroCount 0 ++ wr_be64 hi ++ wr_be64 lo

def sha512_pad_u64 (msg : List UInt8) : List UInt8 :=
  msg ++ sha512_pad_suffix_u64 msg.length

theorem sha512_pad_suffix_u64_eq_fips (len : Nat) (hbound : len < 2 ^ 64) :
    sha512_pad_suffix_u64 len = sha512_pad_suffix len := by
  unfold sha512_pad_suffix_u64 sha512_pad_suffix
  dsimp only
  rw [sha512_bitlen_hi_eq len hbound, sha512_bitlen_lo_eq len hbound]

theorem sha512_pad_length_mod128 (msg : List UInt8) : (sha512_pad msg).length % 128 = 0 := by
  simp [sha512_pad, sha512_pad_suffix, wr_be64_length]
  omega

/-- Pure FIPS 180-4 SHA-512 specification. -/
def sha512_spec (msg : List UInt8) : List UInt8 :=
  sha512_state_to_bytes (sha512_consume_blocks SHA512_H0 (sha512_pad msg)).1

/-- SHA-512 specification with 64-bit byte counter (`uint64_t nb`). -/
def sha512_spec_u64 (msg : List UInt8) : List UInt8 :=
  sha512_state_to_bytes (sha512_consume_blocks SHA512_H0 (sha512_pad_u64 msg)).1

theorem sha512_spec_u64_eq_spec (msg : List UInt8) (hbound : msg.length < 2 ^ 64) :
    sha512_spec_u64 msg = sha512_spec msg := by
  unfold sha512_spec_u64 sha512_spec sha512_pad_u64 sha512_pad
  rw [sha512_pad_suffix_u64_eq_fips msg.length hbound]

theorem sha512_spec_length (msg : List UInt8) : (sha512_spec msg).length = 64 :=
  sha512_state_to_bytes_length _

theorem sha512_spec_u64_length (msg : List UInt8) : (sha512_spec_u64 msg).length = 64 :=
  sha512_state_to_bytes_length _

/-! ## Section 3: Exact Streaming State-Machine Mirror of `core/seed/hash.c` (SHA-512) -/

/-- Exact streaming state mirror of `Sha512Ctx` in `core/seed/hash.h`.
    `buf` stores the active prefix `c->buf[0..c->pos)` with `pos = buf.length < 128`. -/
structure Sha512Ctx where
  h   : Sha512State
  buf : List UInt8
  nb  : UInt64
deriving DecidableEq, Repr

def Sha512Ctx.Valid (c : Sha512Ctx) : Prop := c.buf.length < 128

/-- Exact mirror of `sha512_init` in `core/seed/hash.c`. -/
def sha512_init : Sha512Ctx :=
  { h := SHA512_H0, buf := [], nb := 0 }

theorem sha512_init_valid : sha512_init.Valid := by
  simp [Sha512Ctx.Valid, sha512_init]

/-- Exact 3-phase mirror of `sha512_update` in `core/seed/hash.c`:
    1. Top up partial `buf` if `pos > 0`, compressing on hitting 128 bytes;
    2. Compress full 128-byte blocks directly from input;
    3. Copy remaining `< 128` bytes into `buf`. -/
def sha512_update (c : Sha512Ctx) (p : List UInt8) : Sha512Ctx :=
  let nb' := c.nb + UInt64.ofNat p.length
  let (h1, buf1, rest1) :=
    if c.buf.length > 0 then
      let take := min (128 - c.buf.length) p.length
      let buf' := c.buf ++ p.take take
      let rest := p.drop take
      if buf'.length == 128 then
        (sha512_compress c.h buf', [], rest)
      else
        (c.h, buf', rest)
    else
      (c.h, c.buf, p)
  if rest1.isEmpty then
    { h := h1, buf := buf1, nb := nb' }
  else
    let (h2, buf2) := sha512_consume_blocks h1 rest1
    { h := h2, buf := buf2, nb := nb' }

/-- Exact mirror of `sha512_final` in `core/seed/hash.c`, including the 112-byte pad threshold. -/
def sha512_final (c : Sha512Ctx) : List UInt8 :=
  let hi := c.nb >>> 61
  let lo := c.nb <<< 3
  let buf1 := c.buf ++ [0x80]
  let (h1, buf2) :=
    if buf1.length > 112 then
      let full := buf1 ++ List.replicate (128 - buf1.length) 0
      (sha512_compress c.h full, [])
    else
      (c.h, buf1)
  let lastBlk := buf2 ++ List.replicate (112 - buf2.length) 0 ++ wr_be64 hi ++ wr_be64 lo
  let hFinal := sha512_compress h1 lastBlk
  sha512_state_to_bytes hFinal

theorem sha512_final_length (c : Sha512Ctx) : (sha512_final c).length = 64 :=
  sha512_state_to_bytes_length _

/-- Master characterization: `sha512_update` equals canonical 128-byte block consumption. -/
theorem sha512_update_eq_consume (c : Sha512Ctx) (hvalid : c.Valid) (p : List UInt8) :
    sha512_update c p =
      let r := sha512_consume_blocks c.h (c.buf ++ p)
      { h := r.1, buf := r.2, nb := c.nb + UInt64.ofNat p.length } := by
  unfold sha512_update
  have hlt : c.buf.length < 128 := hvalid
  by_cases hpos : c.buf.length > 0
  · simp only [hpos, ↓reduceIte]
    by_cases hsum : c.buf.length + p.length < 128
    · have hmin : min (128 - c.buf.length) p.length = p.length := by omega
      have htake : p.take (min (128 - c.buf.length) p.length) = p := by
        rw [hmin]; exact List.take_of_length_le (Nat.le_refl _)
      have hdrop : p.drop (min (128 - c.buf.length) p.length) = [] := by
        rw [hmin]; exact List.drop_of_length_le (Nat.le_refl _)
      have hne128 : c.buf.length + p.length ≠ 128 := by omega
      have hcons : sha512_consume_blocks c.h (c.buf ++ p) = (c.h, c.buf ++ p) :=
        sha512_consume_blocks_lt c.h (c.buf ++ p) (by simp; omega)
      simp [htake, hdrop, hne128, hcons]
    · have hmin : min (128 - c.buf.length) p.length = 128 - c.buf.length := by omega
      have hblk_len : (c.buf ++ p.take (128 - c.buf.length)).length = 128 := by
        simp [List.length_take]; omega
      have hsplit : c.buf ++ p = (c.buf ++ p.take (128 - c.buf.length)) ++ p.drop (128 - c.buf.length) := by
        rw [List.append_assoc, List.take_append_drop]
      have hcons :
          sha512_consume_blocks c.h (c.buf ++ p) =
            sha512_consume_blocks (sha512_compress c.h (c.buf ++ p.take (128 - c.buf.length)))
              (p.drop (128 - c.buf.length)) := by
        rw [hsplit]
        exact sha512_consume_blocks_block c.h (c.buf ++ p.take (128 - c.buf.length))
          (p.drop (128 - c.buf.length)) hblk_len
      have heq128 : ((c.buf ++ p.take (128 - c.buf.length)).length == 128) = true := by
        simp [hblk_len]
      simp only [hmin, heq128, ↓reduceIte]
      cases hd : p.drop (128 - c.buf.length) with
      | nil =>
        have hcons0 :
            sha512_consume_blocks (sha512_compress c.h (c.buf ++ p.take (128 - c.buf.length))) [] =
              (sha512_compress c.h (c.buf ++ p.take (128 - c.buf.length)), []) :=
          sha512_consume_blocks_lt _ [] (by decide)
        simp [hcons, hd, hcons0]
      | cons b bs =>
        simp [hcons, hd]
  · have hnil : c.buf = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [hnil, List.nil_append, List.length_nil, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte]
    cases hp : p with
    | nil =>
      have hcons0 : sha512_consume_blocks c.h [] = (c.h, []) :=
        sha512_consume_blocks_lt c.h [] (by decide)
      simp [hcons0]
    | cons b bs =>
      simp

theorem sha512_update_valid (c : Sha512Ctx) (hvalid : c.Valid) (p : List UInt8) :
    (sha512_update c p).Valid := by
  rw [sha512_update_eq_consume c hvalid p]
  exact sha512_consume_blocks_rem_lt c.h (c.buf ++ p)

theorem sha512_update_empty (c : Sha512Ctx) (hvalid : c.Valid) :
    sha512_update c [] = c := by
  rw [sha512_update_eq_consume c hvalid []]
  have hcons : sha512_consume_blocks c.h c.buf = (c.h, c.buf) :=
    sha512_consume_blocks_lt c.h c.buf hvalid
  simp [hcons]

/-- Chunking invariance for `sha512_update`: arbitrary split `xs ++ ys` equals one call. -/
theorem sha512_update_append (c : Sha512Ctx) (hvalid : c.Valid) (xs ys : List UInt8) :
    sha512_update (sha512_update c xs) ys = sha512_update c (xs ++ ys) := by
  have hv1 : (sha512_update c xs).Valid := sha512_update_valid c hvalid xs
  rw [sha512_update_eq_consume _ hv1 ys, sha512_update_eq_consume c hvalid xs,
      sha512_update_eq_consume c hvalid (xs ++ ys)]
  have hcat := sha512_consume_blocks_append c.h (c.buf ++ xs) ys
  simp only [List.append_assoc] at hcat
  simp only [List.length_append, UInt64.ofNat_add, UInt64.add_assoc, hcat]

/-- Multi-chunk invariance for `sha512_update`: any sequence of update calls equals one call on `chunks.flatten`. -/
theorem sha512_update_chunks (c : Sha512Ctx) (hvalid : c.Valid) (chunks : List (List UInt8)) :
    chunks.foldl sha512_update c = sha512_update c chunks.flatten := by
  induction chunks generalizing c with
  | nil =>
    simp [sha512_update_empty c hvalid]
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.flatten_cons]
    have hv1 : (sha512_update c hd).Valid := sha512_update_valid c hvalid hd
    rw [ih (sha512_update c hd) hv1, sha512_update_append c hvalid hd tl.flatten]

private theorem list_replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

private theorem sha512_final_pad_eq (h : Sha512State) (buf : List UInt8) (len : Nat)
    (hr_lt : buf.length < 128) (hr_mod : buf.length = len % 128) :
    sha512_final { h := h, buf := buf, nb := UInt64.ofNat len } =
      sha512_state_to_bytes (sha512_consume_blocks h
        (buf ++ ([(0x80 : UInt8)] ++ List.replicate ((239 - len % 128) % 128) (0 : UInt8) ++
          wr_be64 (UInt64.ofNat len >>> 61) ++ wr_be64 (UInt64.ofNat len <<< 3)))).1 := by
  unfold sha512_final
  congr 1
  by_cases h112 : buf.length + 1 > 112
  · have hz : (239 - len % 128) % 128 = (128 - (buf.length + 1)) + 112 := by omega
    simp only [List.length_append, List.length_singleton, h112, ↓reduceIte, List.nil_append,
               List.length_nil, Nat.sub_zero, hz, list_replicate_add]
    let blk1 : List UInt8 := buf ++ [(0x80 : UInt8)] ++ List.replicate (128 - (buf.length + 1)) (0 : UInt8)
    let blk2 : List UInt8 := List.replicate 112 (0 : UInt8) ++ wr_be64 (UInt64.ofNat len >>> 61) ++
                wr_be64 (UInt64.ofNat len <<< 3)
    have hlen1 : blk1.length = 128 := by simp [blk1]; omega
    have hlen2 : blk2.length = 128 := by simp [blk2, wr_be64_length]
    have hassoc :
        buf ++ ([(0x80 : UInt8)] ++ (List.replicate (128 - (buf.length + 1)) (0 : UInt8) ++ List.replicate 112 (0 : UInt8)) ++
          wr_be64 (UInt64.ofNat len >>> 61) ++ wr_be64 (UInt64.ofNat len <<< 3))
        = blk1 ++ (blk2 ++ []) := by
      simp [blk1, blk2, List.append_assoc]
    rw [hassoc, sha512_consume_blocks_block h blk1 (blk2 ++ []) hlen1,
        sha512_consume_blocks_block _ blk2 [] hlen2,
        sha512_consume_blocks_lt _ [] (by decide)]
  · have hz : (239 - len % 128) % 128 = 112 - (buf.length + 1) := by omega
    simp only [List.length_append, List.length_singleton, h112, ↓reduceIte, hz]
    let blk : List UInt8 := buf ++ [(0x80 : UInt8)] ++ List.replicate (112 - (buf.length + 1)) (0 : UInt8) ++
               wr_be64 (UInt64.ofNat len >>> 61) ++ wr_be64 (UInt64.ofNat len <<< 3)
    have hlen : blk.length = 128 := by simp [blk, wr_be64_length]; omega
    have hassoc :
        buf ++ ([(0x80 : UInt8)] ++ List.replicate (112 - (buf.length + 1)) (0 : UInt8) ++
          wr_be64 (UInt64.ofNat len >>> 61) ++ wr_be64 (UInt64.ofNat len <<< 3))
        = blk ++ [] := by
      simp [blk, List.append_assoc]
    rw [hassoc, sha512_consume_blocks_block h blk [] hlen,
        sha512_consume_blocks_lt _ [] (by decide)]

/-- Unconditional SHA-512 streaming equivalence (with `uint64_t` byte counter `nb`). -/
theorem sha512_streaming_equiv_u64 (msg : List UInt8) :
    sha512_final (sha512_update sha512_init msg) = sha512_spec_u64 msg := by
  rw [sha512_update_eq_consume sha512_init sha512_init_valid msg]
  unfold sha512_spec_u64 sha512_pad_u64 sha512_pad_suffix_u64
  simp only [sha512_init, List.nil_append, UInt64.zero_add]
  have hcat := sha512_consume_blocks_append SHA512_H0 msg
    ([(0x80 : UInt8)] ++ List.replicate ((239 - msg.length % 128) % 128) (0 : UInt8) ++
      wr_be64 (UInt64.ofNat msg.length >>> 61) ++ wr_be64 (UInt64.ofNat msg.length <<< 3))
  dsimp only at hcat
  rw [← hcat]
  exact sha512_final_pad_eq
    (sha512_consume_blocks SHA512_H0 msg).1
    (sha512_consume_blocks SHA512_H0 msg).2
    msg.length
    (sha512_consume_blocks_rem_lt SHA512_H0 msg)
    (sha512_consume_blocks_rem_mod SHA512_H0 msg)

/-- Exact FIPS 180-4 SHA-512 streaming equivalence for all messages fitting `uint64_t nb` (`< 2^64` bytes). -/
theorem sha512_streaming_equiv (msg : List UInt8) (hbound : msg.length < 2 ^ 64) :
    sha512_final (sha512_update sha512_init msg) = sha512_spec msg := by
  rw [sha512_streaming_equiv_u64 msg, sha512_spec_u64_eq_spec msg hbound]

/-- Multi-chunk SHA-512 streaming equivalence against FIPS 180-4. -/
theorem sha512_streaming_chunks_equiv (chunks : List (List UInt8))
    (hbound : chunks.flatten.length < 2 ^ 64) :
    sha512_final (chunks.foldl sha512_update sha512_init) = sha512_spec chunks.flatten := by
  rw [sha512_update_chunks sha512_init sha512_init_valid chunks,
      sha512_streaming_equiv chunks.flatten hbound]

/-! ## Section 4: FIPS 202 SHA3-512 Pure Mathematical Specification -/

/-- 1600-bit Keccak state as 25 64-bit lanes indexed by `x + 5 * y`. -/
structure KeccakState where
  l0  : UInt64
  l1  : UInt64
  l2  : UInt64
  l3  : UInt64
  l4  : UInt64
  l5  : UInt64
  l6  : UInt64
  l7  : UInt64
  l8  : UInt64
  l9  : UInt64
  l10 : UInt64
  l11 : UInt64
  l12 : UInt64
  l13 : UInt64
  l14 : UInt64
  l15 : UInt64
  l16 : UInt64
  l17 : UInt64
  l18 : UInt64
  l19 : UInt64
  l20 : UInt64
  l21 : UInt64
  l22 : UInt64
  l23 : UInt64
  l24 : UInt64
deriving DecidableEq, Repr

def KeccakState.zero : KeccakState :=
  { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0,
    l5 := 0, l6 := 0, l7 := 0, l8 := 0, l9 := 0,
    l10 := 0, l11 := 0, l12 := 0, l13 := 0, l14 := 0,
    l15 := 0, l16 := 0, l17 := 0, l18 := 0, l19 := 0,
    l20 := 0, l21 := 0, l22 := 0, l23 := 0, l24 := 0 }

def KeccakState.getLane (s : KeccakState) : Nat → UInt64
  | 0  => s.l0  | 1  => s.l1  | 2  => s.l2  | 3  => s.l3  | 4  => s.l4
  | 5  => s.l5  | 6  => s.l6  | 7  => s.l7  | 8  => s.l8  | 9  => s.l9
  | 10 => s.l10 | 11 => s.l11 | 12 => s.l12 | 13 => s.l13 | 14 => s.l14
  | 15 => s.l15 | 16 => s.l16 | 17 => s.l17 | 18 => s.l18 | 19 => s.l19
  | 20 => s.l20 | 21 => s.l21 | 22 => s.l22 | 23 => s.l23 | 24 => s.l24
  | _  => 0

def KeccakState.setLane (s : KeccakState) (idx : Nat) (v : UInt64) : KeccakState :=
  match idx with
  | 0  => { s with l0  := v } | 1  => { s with l1  := v } | 2  => { s with l2  := v }
  | 3  => { s with l3  := v } | 4  => { s with l4  := v } | 5  => { s with l5  := v }
  | 6  => { s with l6  := v } | 7  => { s with l7  := v } | 8  => { s with l8  := v }
  | 9  => { s with l9  := v } | 10 => { s with l10 := v } | 11 => { s with l11 := v }
  | 12 => { s with l12 := v } | 13 => { s with l13 := v } | 14 => { s with l14 := v }
  | 15 => { s with l15 := v } | 16 => { s with l16 := v } | 17 => { s with l17 := v }
  | 18 => { s with l18 := v } | 19 => { s with l19 := v } | 20 => { s with l20 := v }
  | 21 => { s with l21 := v } | 22 => { s with l22 := v } | 23 => { s with l23 := v }
  | 24 => { s with l24 := v }
  | _  => s

/-- FIPS 202 §3.2.5 Keccak-f[1600] round constants `KECCAK_RC[0..23]`. -/
def KECCAK_RC : List UInt64 :=
  [ 0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008 ]

theorem KECCAK_RC_length : KECCAK_RC.length = 24 := rfl

/-- FIPS 202 §3.2.2 Table 2 lane rotation offsets `KECCAK_RHO[x + 5 * y]`. -/
def KECCAK_RHO : List Nat :=
  [  0,  1, 62, 28, 27,
    36, 44,  6, 55, 20,
     3, 10, 43, 25, 39,
    41, 45, 15, 21,  8,
    18,  2, 61, 56, 14 ]

theorem KECCAK_RHO_length : KECCAK_RHO.length = 25 := rfl

/-- FIPS 202 §3.2.3 lane permutation table `KECCAK_PI[dst] = src` where `A'[x,y] = A[(x+3y) mod 5, x]`. -/
def KECCAK_PI : List Nat :=
  [  0,  6, 12, 18, 24,
     3,  9, 10, 16, 22,
     1,  7, 13, 19, 20,
     4,  5, 11, 17, 23,
     2,  8, 14, 15, 21 ]

theorem KECCAK_PI_length : KECCAK_PI.length = 25 := rfl

/-- Check that `KECCAK_PI` matches the closed-form FIPS 202 formula `(x + 3*y) % 5 + 5 * x`. -/
theorem KECCAK_PI_matches_formula :
    (List.range 25).map (fun i =>
      let x := i % 5
      let y := i / 5
      (x + 3 * y) % 5 + 5 * x) = KECCAK_PI := by
  decide

/-- FIPS 202 §3.2.1 Algorithm 1: `theta`. -/
def keccak_theta (a : KeccakState) : KeccakState :=
  let c0 := a.l0 ^^^ a.l5 ^^^ a.l10 ^^^ a.l15 ^^^ a.l20
  let c1 := a.l1 ^^^ a.l6 ^^^ a.l11 ^^^ a.l16 ^^^ a.l21
  let c2 := a.l2 ^^^ a.l7 ^^^ a.l12 ^^^ a.l17 ^^^ a.l22
  let c3 := a.l3 ^^^ a.l8 ^^^ a.l13 ^^^ a.l18 ^^^ a.l23
  let c4 := a.l4 ^^^ a.l9 ^^^ a.l14 ^^^ a.l19 ^^^ a.l24
  let d0 := c4 ^^^ rol64 c1 1
  let d1 := c0 ^^^ rol64 c2 1
  let d2 := c1 ^^^ rol64 c3 1
  let d3 := c2 ^^^ rol64 c4 1
  let d4 := c3 ^^^ rol64 c0 1
  { l0  := a.l0  ^^^ d0, l1  := a.l1  ^^^ d1, l2  := a.l2  ^^^ d2, l3  := a.l3  ^^^ d3, l4  := a.l4  ^^^ d4,
    l5  := a.l5  ^^^ d0, l6  := a.l6  ^^^ d1, l7  := a.l7  ^^^ d2, l8  := a.l8  ^^^ d3, l9  := a.l9  ^^^ d4,
    l10 := a.l10 ^^^ d0, l11 := a.l11 ^^^ d1, l12 := a.l12 ^^^ d2, l13 := a.l13 ^^^ d3, l14 := a.l14 ^^^ d4,
    l15 := a.l15 ^^^ d0, l16 := a.l16 ^^^ d1, l17 := a.l17 ^^^ d2, l18 := a.l18 ^^^ d3, l19 := a.l19 ^^^ d4,
    l20 := a.l20 ^^^ d0, l21 := a.l21 ^^^ d1, l22 := a.l22 ^^^ d2, l23 := a.l23 ^^^ d3, l24 := a.l24 ^^^ d4 }

/-- FIPS 202 §3.2.2 Algorithm 2: `rho` via explicit `KECCAK_RHO` table. -/
def keccak_rho (a : KeccakState) : KeccakState :=
  { l0  := rol64Total a.l0  (KECCAK_RHO.getD 0  0), l1  := rol64Total a.l1  (KECCAK_RHO.getD 1  0),
    l2  := rol64Total a.l2  (KECCAK_RHO.getD 2  0), l3  := rol64Total a.l3  (KECCAK_RHO.getD 3  0),
    l4  := rol64Total a.l4  (KECCAK_RHO.getD 4  0), l5  := rol64Total a.l5  (KECCAK_RHO.getD 5  0),
    l6  := rol64Total a.l6  (KECCAK_RHO.getD 6  0), l7  := rol64Total a.l7  (KECCAK_RHO.getD 7  0),
    l8  := rol64Total a.l8  (KECCAK_RHO.getD 8  0), l9  := rol64Total a.l9  (KECCAK_RHO.getD 9  0),
    l10 := rol64Total a.l10 (KECCAK_RHO.getD 10 0), l11 := rol64Total a.l11 (KECCAK_RHO.getD 11 0),
    l12 := rol64Total a.l12 (KECCAK_RHO.getD 12 0), l13 := rol64Total a.l13 (KECCAK_RHO.getD 13 0),
    l14 := rol64Total a.l14 (KECCAK_RHO.getD 14 0), l15 := rol64Total a.l15 (KECCAK_RHO.getD 15 0),
    l16 := rol64Total a.l16 (KECCAK_RHO.getD 16 0), l17 := rol64Total a.l17 (KECCAK_RHO.getD 17 0),
    l18 := rol64Total a.l18 (KECCAK_RHO.getD 18 0), l19 := rol64Total a.l19 (KECCAK_RHO.getD 19 0),
    l20 := rol64Total a.l20 (KECCAK_RHO.getD 20 0), l21 := rol64Total a.l21 (KECCAK_RHO.getD 21 0),
    l22 := rol64Total a.l22 (KECCAK_RHO.getD 22 0), l23 := rol64Total a.l23 (KECCAK_RHO.getD 23 0),
    l24 := rol64Total a.l24 (KECCAK_RHO.getD 24 0) }

/-- FIPS 202 §3.2.3 Algorithm 3: `pi` via explicit `KECCAK_PI` table. -/
def keccak_pi (a : KeccakState) : KeccakState :=
  { l0  := a.getLane (KECCAK_PI.getD 0  0), l1  := a.getLane (KECCAK_PI.getD 1  0),
    l2  := a.getLane (KECCAK_PI.getD 2  0), l3  := a.getLane (KECCAK_PI.getD 3  0),
    l4  := a.getLane (KECCAK_PI.getD 4  0), l5  := a.getLane (KECCAK_PI.getD 5  0),
    l6  := a.getLane (KECCAK_PI.getD 6  0), l7  := a.getLane (KECCAK_PI.getD 7  0),
    l8  := a.getLane (KECCAK_PI.getD 8  0), l9  := a.getLane (KECCAK_PI.getD 9  0),
    l10 := a.getLane (KECCAK_PI.getD 10 0), l11 := a.getLane (KECCAK_PI.getD 11 0),
    l12 := a.getLane (KECCAK_PI.getD 12 0), l13 := a.getLane (KECCAK_PI.getD 13 0),
    l14 := a.getLane (KECCAK_PI.getD 14 0), l15 := a.getLane (KECCAK_PI.getD 15 0),
    l16 := a.getLane (KECCAK_PI.getD 16 0), l17 := a.getLane (KECCAK_PI.getD 17 0),
    l18 := a.getLane (KECCAK_PI.getD 18 0), l19 := a.getLane (KECCAK_PI.getD 19 0),
    l20 := a.getLane (KECCAK_PI.getD 20 0), l21 := a.getLane (KECCAK_PI.getD 21 0),
    l22 := a.getLane (KECCAK_PI.getD 22 0), l23 := a.getLane (KECCAK_PI.getD 23 0),
    l24 := a.getLane (KECCAK_PI.getD 24 0) }

/-- FIPS 202 §3.2.4 Algorithm 4: `chi`. -/
def keccak_chi (a : KeccakState) : KeccakState :=
  { l0  := a.l0  ^^^ ((~~~a.l1)  &&& a.l2),  l1  := a.l1  ^^^ ((~~~a.l2)  &&& a.l3),
    l2  := a.l2  ^^^ ((~~~a.l3)  &&& a.l4),  l3  := a.l3  ^^^ ((~~~a.l4)  &&& a.l0),
    l4  := a.l4  ^^^ ((~~~a.l0)  &&& a.l1),
    l5  := a.l5  ^^^ ((~~~a.l6)  &&& a.l7),  l6  := a.l6  ^^^ ((~~~a.l7)  &&& a.l8),
    l7  := a.l7  ^^^ ((~~~a.l8)  &&& a.l9),  l8  := a.l8  ^^^ ((~~~a.l9)  &&& a.l5),
    l9  := a.l9  ^^^ ((~~~a.l5)  &&& a.l6),
    l10 := a.l10 ^^^ ((~~~a.l11) &&& a.l12), l11 := a.l11 ^^^ ((~~~a.l12) &&& a.l13),
    l12 := a.l12 ^^^ ((~~~a.l13) &&& a.l14), l13 := a.l13 ^^^ ((~~~a.l14) &&& a.l10),
    l14 := a.l14 ^^^ ((~~~a.l10) &&& a.l11),
    l15 := a.l15 ^^^ ((~~~a.l16) &&& a.l17), l16 := a.l16 ^^^ ((~~~a.l17) &&& a.l18),
    l17 := a.l17 ^^^ ((~~~a.l18) &&& a.l19), l18 := a.l18 ^^^ ((~~~a.l19) &&& a.l15),
    l19 := a.l19 ^^^ ((~~~a.l15) &&& a.l16),
    l20 := a.l20 ^^^ ((~~~a.l21) &&& a.l22), l21 := a.l21 ^^^ ((~~~a.l22) &&& a.l23),
    l22 := a.l22 ^^^ ((~~~a.l23) &&& a.l24), l23 := a.l23 ^^^ ((~~~a.l24) &&& a.l20),
    l24 := a.l24 ^^^ ((~~~a.l20) &&& a.l21) }

/-- FIPS 202 §3.2.5 Algorithm 6: `iota`. -/
def keccak_iota (a : KeccakState) (rc : UInt64) : KeccakState :=
  { a with l0 := a.l0 ^^^ rc }

/-- Single FIPS 202 round `iota(chi(pi(rho(theta(a)))), rc)`. -/
def keccak_round_fips (a : KeccakState) (rc : UInt64) : KeccakState :=
  keccak_iota (keccak_chi (keccak_pi (keccak_rho (keccak_theta a)))) rc

/-- Full 24-round FIPS 202 `Keccak-f[1600]` permutation. -/
def keccak_f1600_fips (s : KeccakState) : KeccakState :=
  KECCAK_RC.foldl keccak_round_fips s

/-- Linear 8-byte little-endian pop for fast block XOR. -/
def rd_le64_pop : List UInt8 → UInt64 × List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      (rd_le64_bytes b0 b1 b2 b3 b4 b5 b6 b7, rest)
  | xs => (rd_le64_at xs 0, [])

/-- XOR a 72-byte rate block (9 little-endian 64-bit lanes) into `KeccakState`. -/
def keccak_xor_block72 (s : KeccakState) (blk : List UInt8) : KeccakState :=
  let (w0, r0) := rd_le64_pop blk
  let (w1, r1) := rd_le64_pop r0
  let (w2, r2) := rd_le64_pop r1
  let (w3, r3) := rd_le64_pop r2
  let (w4, r4) := rd_le64_pop r3
  let (w5, r5) := rd_le64_pop r4
  let (w6, r6) := rd_le64_pop r5
  let (w7, r7) := rd_le64_pop r6
  let (w8, _)  := rd_le64_pop r7
  { s with
    l0 := s.l0 ^^^ w0, l1 := s.l1 ^^^ w1, l2 := s.l2 ^^^ w2,
    l3 := s.l3 ^^^ w3, l4 := s.l4 ^^^ w4, l5 := s.l5 ^^^ w5,
    l6 := s.l6 ^^^ w6, l7 := s.l7 ^^^ w7, l8 := s.l8 ^^^ w8 }

/-- Squeeze the first 64 bytes (8 lanes little-endian) for SHA3-512. -/
def sha3_squeeze64 (s : KeccakState) : List UInt8 :=
  wr_le64 s.l0 ++ wr_le64 s.l1 ++ wr_le64 s.l2 ++ wr_le64 s.l3 ++
  wr_le64 s.l4 ++ wr_le64 s.l5 ++ wr_le64 s.l6 ++ wr_le64 s.l7

theorem sha3_squeeze64_length (s : KeccakState) : (sha3_squeeze64 s).length = 64 := rfl

/-- FIPS 202 SHA3-512 padding suffix (`domain 01 || pad10*1(576, 8*|M|+2)`):
    - `rem = len % 72 < 71`: `[0x06] ++ replicate (70 - rem) 0 ++ [0x80]`
    - `rem = 71`: `[0x86]` -/
def sha3_512_pad_suffix (len : Nat) : List UInt8 :=
  let rem := len % 72
  if rem < 71 then
    [0x06] ++ List.replicate (70 - rem) 0 ++ [0x80]
  else
    [0x86]

def sha3_512_pad (msg : List UInt8) : List UInt8 :=
  msg ++ sha3_512_pad_suffix msg.length

theorem sha3_512_pad_length_mod72 (msg : List UInt8) : (sha3_512_pad msg).length % 72 = 0 := by
  unfold sha3_512_pad sha3_512_pad_suffix
  dsimp only
  split <;> simp <;> omega

/-- Structurally recursive FIPS 202 72-byte sponge absorption (fully kernel-reducible). -/
def sha3_absorb_blocks_fips_go : Nat → KeccakState → List UInt8 → KeccakState
  | 0, s, _ => s
  | fuel + 1, s, xs =>
    if xs.length < 72 then
      s
    else
      sha3_absorb_blocks_fips_go fuel (keccak_f1600_fips (keccak_xor_block72 s (xs.take 72))) (xs.drop 72)

/-- Pure FIPS 202 72-byte sponge absorption loop using `keccak_f1600_fips`. -/
def sha3_absorb_blocks_fips (s : KeccakState) (xs : List UInt8) : KeccakState :=
  sha3_absorb_blocks_fips_go (xs.length / 72 + 1) s xs

theorem sha3_absorb_blocks_fips_lt (s : KeccakState) (xs : List UInt8) (hlt : xs.length < 72) :
    sha3_absorb_blocks_fips s xs = s := by
  unfold sha3_absorb_blocks_fips sha3_absorb_blocks_fips_go
  simp [hlt]

theorem sha3_absorb_blocks_fips_ge (s : KeccakState) (xs : List UInt8) (hge : 72 ≤ xs.length) :
    sha3_absorb_blocks_fips s xs =
      sha3_absorb_blocks_fips (keccak_f1600_fips (keccak_xor_block72 s (xs.take 72))) (xs.drop 72) := by
  unfold sha3_absorb_blocks_fips
  have hnot : ¬(xs.length < 72) := by omega
  have hdiv : xs.length / 72 = (xs.drop 72).length / 72 + 1 := by
    simp [List.length_drop]; omega
  simp only [sha3_absorb_blocks_fips_go, hnot, ↓reduceIte, hdiv]

/-- Pure FIPS 202 SHA3-512 specification. -/
def sha3_512_spec (msg : List UInt8) : List UInt8 :=
  sha3_squeeze64 (sha3_absorb_blocks_fips KeccakState.zero (sha3_512_pad msg))

theorem sha3_512_spec_length (msg : List UInt8) : (sha3_512_spec msg).length = 64 :=
  sha3_squeeze64_length _

/-! ## Section 5: Exact Streaming State-Machine Mirror of `core/seed/hash.c` (SHA3-512) -/

/-- Parametric fused 24-step `rho+pi` loop for fast symbolic equivalence proof. -/
def keccak_rho_pi_c_steps_gen (rot : UInt64 → Nat → UInt64) :
    Nat → Nat → Nat → Nat → Nat → UInt64 → KeccakState → KeccakState
  | 0, _, _, _, _, _, a => a
  | rem + 1, t, x, y, r, cur, a =>
    let nx := y
    let ny := (2 * x + 3 * y) % 5
    let r' := (r + t) &&& 63
    let idx := nx + 5 * ny
    let tmp := a.getLane idx
    let a' := a.setLane idx (rot cur r')
    keccak_rho_pi_c_steps_gen rot rem (t + 1) nx ny r' tmp a'

/-- Exact step-by-step mirror of `core/seed/hash.c` lines 98-103 (`r = (r + t) & 63`). -/
def keccak_rho_pi_c (a : KeccakState) : KeccakState :=
  keccak_rho_pi_c_steps_gen (fun v r => rol64 v (UInt64.ofNat r)) 24 1 1 0 0 a.l1 a

/-- Verify all 24 rotation amounts `r = (r + t) & 63` for `t = 1..24` lie strictly in `[1, 63]`,
    proving zero shift-by-64 undefined behavior in `ROL64(cur, r)` in `core/seed/hash.c`. -/
def keccak_rho_pi_shifts : List Nat :=
  let rec go : Nat → Nat → Nat → List Nat
    | 0, _, _ => []
    | rem + 1, t, r =>
      let r' := (r + t) &&& 63
      r' :: go rem (t + 1) r'
  go 24 1 0

theorem keccak_rho_pi_shifts_in_range :
    keccak_rho_pi_shifts.all (fun r => 1 ≤ r && r ≤ 63) = true := by
  decide

/-- Parametric FIPS `rho` (lane 0 unchanged, lanes 1..24 rotated by `KECCAK_RHO`). -/
private def keccak_rho_gen (rot : UInt64 → Nat → UInt64) (a : KeccakState) : KeccakState :=
  { l0  := a.l0,
    l1  := rot a.l1  (KECCAK_RHO.getD 1  0), l2  := rot a.l2  (KECCAK_RHO.getD 2  0),
    l3  := rot a.l3  (KECCAK_RHO.getD 3  0), l4  := rot a.l4  (KECCAK_RHO.getD 4  0),
    l5  := rot a.l5  (KECCAK_RHO.getD 5  0), l6  := rot a.l6  (KECCAK_RHO.getD 6  0),
    l7  := rot a.l7  (KECCAK_RHO.getD 7  0), l8  := rot a.l8  (KECCAK_RHO.getD 8  0),
    l9  := rot a.l9  (KECCAK_RHO.getD 9  0), l10 := rot a.l10 (KECCAK_RHO.getD 10 0),
    l11 := rot a.l11 (KECCAK_RHO.getD 11 0), l12 := rot a.l12 (KECCAK_RHO.getD 12 0),
    l13 := rot a.l13 (KECCAK_RHO.getD 13 0), l14 := rot a.l14 (KECCAK_RHO.getD 14 0),
    l15 := rot a.l15 (KECCAK_RHO.getD 15 0), l16 := rot a.l16 (KECCAK_RHO.getD 16 0),
    l17 := rot a.l17 (KECCAK_RHO.getD 17 0), l18 := rot a.l18 (KECCAK_RHO.getD 18 0),
    l19 := rot a.l19 (KECCAK_RHO.getD 19 0), l20 := rot a.l20 (KECCAK_RHO.getD 20 0),
    l21 := rot a.l21 (KECCAK_RHO.getD 21 0), l22 := rot a.l22 (KECCAK_RHO.getD 22 0),
    l23 := rot a.l23 (KECCAK_RHO.getD 23 0), l24 := rot a.l24 (KECCAK_RHO.getD 24 0) }

private theorem nat_land_63_eq_mod (n : Nat) : n &&& 63 = n % 64 := by
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod]

private def keccak_rho_pi_c_steps_mod (rot : UInt64 → Nat → UInt64) :
    Nat → Nat → Nat → Nat → Nat → UInt64 → KeccakState → KeccakState
  | 0, _, _, _, _, _, a => a
  | rem + 1, t, x, y, r, cur, a =>
    let nx := y
    let ny := (2 * x + 3 * y) % 5
    let r' := (r + t) % 64
    let idx := nx + 5 * ny
    let tmp := a.getLane idx
    let a' := a.setLane idx (rot cur r')
    keccak_rho_pi_c_steps_mod rot rem (t + 1) nx ny r' tmp a'

private theorem keccak_rho_pi_c_steps_gen_eq_mod (rot : UInt64 → Nat → UInt64) :
    ∀ (rem t x y r : Nat) (cur : UInt64) (a : KeccakState),
      keccak_rho_pi_c_steps_gen rot rem t x y r cur a =
        keccak_rho_pi_c_steps_mod rot rem t x y r cur a
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, t, x, y, r, cur, a => by
    simp only [keccak_rho_pi_c_steps_gen, keccak_rho_pi_c_steps_mod, nat_land_63_eq_mod]
    exact keccak_rho_pi_c_steps_gen_eq_mod rot rem (t + 1) y ((2 * x + 3 * y) % 5) ((r + t) % 64) _ _

private theorem keccak_rho_pi_c_steps_mod_succ (rot : UInt64 → Nat → UInt64)
    (rem t x y r : Nat) (cur : UInt64) (a : KeccakState) :
    keccak_rho_pi_c_steps_mod rot (rem + 1) t x y r cur a =
      keccak_rho_pi_c_steps_mod rot rem (t + 1) y ((2 * x + 3 * y) % 5) ((r + t) % 64)
        (a.getLane (y + 5 * ((2 * x + 3 * y) % 5)))
        (a.setLane (y + 5 * ((2 * x + 3 * y) % 5)) (rot cur ((r + t) % 64))) := rfl

private theorem keccak_rho_pi_gen_eq (rot : UInt64 → Nat → UInt64) (a : KeccakState) :
    keccak_rho_pi_c_steps_gen rot 24 1 1 0 0 a.l1 a = keccak_pi (keccak_rho_gen rot a) := by
  rw [keccak_rho_pi_c_steps_gen_eq_mod]
  cases a
  repeat (
    rw [keccak_rho_pi_c_steps_mod_succ]
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, KeccakState.getLane, KeccakState.setLane])
  rfl

/-- Symbolic proof that `core/seed/hash.c`'s fused `rho+pi` loop equals FIPS 202 `pi (rho a)`
    for ALL `2^1600` possible `KeccakState` values! -/
theorem keccak_rho_pi_c_eq_fips (a : KeccakState) :
    keccak_rho_pi_c a = keccak_pi (keccak_rho a) := by
  unfold keccak_rho_pi_c
  rw [keccak_rho_pi_gen_eq]
  rfl

/-- Exact mirror of `core/seed/hash.c` 7-bit LFSR (`0x71`) round-constant loop (lines 109-112). -/
def keccak_lfsr_rc_bits : Nat → Nat → UInt8 → UInt64 → UInt8 × UInt64
  | 0, _, lfsr, rc => (lfsr, rc)
  | rem + 1, j, lfsr, rc =>
    let rc' := if (lfsr &&& 1) != 0 then rc ^^^ ((1 : UInt64) <<< UInt64.ofNat ((1 <<< j) - 1)) else rc
    let lfsr' := (lfsr <<< 1) ^^^ (if (lfsr &&& 0x80) != 0 then (0x71 : UInt8) else 0)
    keccak_lfsr_rc_bits rem (j + 1) lfsr' rc'

def keccak_lfsr_rc_list : Nat → UInt8 → List UInt64
  | 0, _ => []
  | rem + 1, lfsr =>
    let (lfsr', rc) := keccak_lfsr_rc_bits 7 0 lfsr 0
    rc :: keccak_lfsr_rc_list rem lfsr'

def keccak_lfsr_all_rcs : List UInt64 :=
  keccak_lfsr_rc_list 24 1

/-- Machine-checked proof that `core/seed/hash.c`'s LFSR generates the exact 24 FIPS 202 `KECCAK_RC` constants. -/
theorem keccak_rc_lfsr_eq_table : keccak_lfsr_all_rcs = KECCAK_RC := by
  decide

/-- Exact 24-round mirror of `keccak_f1600` in `core/seed/hash.c` (lines 89-116). -/
def keccak_f1600_c_loop : Nat → UInt8 → KeccakState → KeccakState
  | 0, _, a => a
  | rem + 1, lfsr, a =>
    let a1 := keccak_theta a
    let a2 := keccak_rho_pi_c a1
    let a3 := keccak_chi a2
    let (lfsr', rc) := keccak_lfsr_rc_bits 7 0 lfsr 0
    let a4 := keccak_iota a3 rc
    keccak_f1600_c_loop rem lfsr' a4

def keccak_f1600_c (s : KeccakState) : KeccakState :=
  keccak_f1600_c_loop 24 1 s

private theorem keccak_f1600_c_loop_eq_foldl (n : Nat) (lfsr : UInt8) (a : KeccakState) :
    keccak_f1600_c_loop n lfsr a =
      (keccak_lfsr_rc_list n lfsr).foldl keccak_round_fips a := by
  induction n generalizing lfsr a with
  | zero => rfl
  | succ k ih =>
    simp only [keccak_f1600_c_loop, keccak_lfsr_rc_list, List.foldl_cons]
    rw [keccak_rho_pi_c_eq_fips (keccak_theta a)]
    exact ih (keccak_lfsr_rc_bits 7 0 lfsr 0).1 (keccak_round_fips a (keccak_lfsr_rc_bits 7 0 lfsr 0).2)

/-- Full permutation equivalence: `core/seed/hash.c`'s `keccak_f1600` equals FIPS 202 `Keccak-f[1600]`
    for ALL `2^1600` states! -/
theorem keccak_f1600_c_eq_fips (s : KeccakState) :
    keccak_f1600_c s = keccak_f1600_fips s := by
  unfold keccak_f1600_c keccak_f1600_fips
  rw [keccak_f1600_c_loop_eq_foldl 24 1 s]
  change (keccak_lfsr_all_rcs).foldl keccak_round_fips s = KECCAK_RC.foldl keccak_round_fips s
  rw [keccak_rc_lfsr_eq_table]

/-- Exact streaming state mirror of `Sha3Ctx` in `core/seed/hash.h`. -/
structure Sha3Ctx where
  s   : KeccakState
  pos : Nat
deriving DecidableEq, Repr

def Sha3Ctx.Valid (c : Sha3Ctx) : Prop := c.pos < 72

/-- Exact mirror of `sha3_512_init` in `core/seed/hash.c`. -/
def sha3_init : Sha3Ctx :=
  { s := KeccakState.zero, pos := 0 }

abbrev sha3_512_init : Sha3Ctx := sha3_init

theorem sha3_init_valid : sha3_init.Valid := by
  simp [Sha3Ctx.Valid, sha3_init]

/-- XOR a single byte into `s[pos >> 3]` shifted by `(pos & 7) * 8`, matching `core/seed/hash.c`. -/
def keccak_xor_byte (s : KeccakState) (pos : Nat) (b : UInt8) : KeccakState :=
  let lane := pos >>> 3
  let sh := UInt64.ofNat ((pos &&& 7) * 8)
  s.setLane lane (s.getLane lane ^^^ (b.toUInt64 <<< sh))

/-- Canonical 1-byte sponge absorption step. -/
def sha3_absorb_byte (c : Sha3Ctx) (b : UInt8) : Sha3Ctx :=
  let s1 := keccak_xor_byte c.s c.pos b
  let pos1 := c.pos + 1
  if pos1 == 72 then
    { s := keccak_f1600_c s1, pos := 0 }
  else
    { s := s1, pos := pos1 }

/-- Loop 1 of `sha3_512_update`: `while (off < n && c->pos > 0)`. -/
def sha3_update_loop1 (c : Sha3Ctx) : List UInt8 → Sha3Ctx × List UInt8
  | [] => (c, [])
  | b :: rest =>
    if c.pos > 0 then
      sha3_update_loop1 (sha3_absorb_byte c b) rest
    else
      (c, b :: rest)

/-- Structurally recursive Loop 2 of `sha3_512_update` (fully kernel-reducible). -/
def sha3_update_loop2_go : Nat → KeccakState → List UInt8 → KeccakState × List UInt8
  | 0, s, xs => (s, xs)
  | fuel + 1, s, xs =>
    if xs.length < 72 then
      (s, xs)
    else
      sha3_update_loop2_go fuel (keccak_f1600_c (keccak_xor_block72 s (xs.take 72))) (xs.drop 72)

/-- Loop 2 of `sha3_512_update`: `while (n - off >= 72)` with 9-lane `rd_le64_h` XOR. -/
def sha3_update_loop2 (s : KeccakState) (xs : List UInt8) : KeccakState × List UInt8 :=
  sha3_update_loop2_go (xs.length / 72 + 1) s xs

private theorem sha3_update_loop2_lt (s : KeccakState) (xs : List UInt8) (hlt : xs.length < 72) :
    sha3_update_loop2 s xs = (s, xs) := by
  unfold sha3_update_loop2 sha3_update_loop2_go
  simp [hlt]

private theorem sha3_update_loop2_ge (s : KeccakState) (xs : List UInt8) (hge : 72 ≤ xs.length) :
    sha3_update_loop2 s xs =
      sha3_update_loop2 (keccak_f1600_c (keccak_xor_block72 s (xs.take 72))) (xs.drop 72) := by
  unfold sha3_update_loop2
  have hnot : ¬(xs.length < 72) := by omega
  have hdiv : xs.length / 72 = (xs.drop 72).length / 72 + 1 := by
    simp [List.length_drop]; omega
  simp only [sha3_update_loop2_go, hnot, ↓reduceIte, hdiv]

/-- Loop 3 of `sha3_512_update`: `while (off < n)` absorbing remaining `< 72` bytes. -/
def sha3_update_loop3 (c : Sha3Ctx) : List UInt8 → Sha3Ctx
  | [] => c
  | b :: rest =>
    sha3_update_loop3 { s := keccak_xor_byte c.s c.pos b, pos := c.pos + 1 } rest

/-- Exact 3-loop mirror of `sha3_512_update` in `core/seed/hash.c` (lines 119-134). -/
def sha3_update (c : Sha3Ctx) (p : List UInt8) : Sha3Ctx :=
  let (c1, rest1) := sha3_update_loop1 c p
  if rest1.isEmpty then
    c1
  else
    let (s2, rest2) := sha3_update_loop2 c1.s rest1
    sha3_update_loop3 { s := s2, pos := 0 } rest2

abbrev sha3_512_update : Sha3Ctx → List UInt8 → Sha3Ctx := sha3_update

/-- Exact mirror of `sha3_512_final` in `core/seed/hash.c` (lines 135-141). -/
def sha3_final (c : Sha3Ctx) : List UInt8 :=
  let s1 := keccak_xor_byte c.s c.pos 0x06
  let s2 := { s1 with l8 := s1.l8 ^^^ ((0x80 : UInt8).toUInt64 <<< 56) }
  sha3_squeeze64 (keccak_f1600_c s2)

abbrev sha3_512_final : Sha3Ctx → List UInt8 := sha3_final

theorem sha3_final_length (c : Sha3Ctx) : (sha3_final c).length = 64 :=
  sha3_squeeze64_length _

/-! ### SHA3-512 Streaming and Padding Equivalence Proofs -/

private theorem sha3_absorb_byte_valid (c : Sha3Ctx) (hvalid : c.Valid) (b : UInt8) :
    (sha3_absorb_byte c b).Valid := by
  unfold sha3_absorb_byte Sha3Ctx.Valid at *
  dsimp only
  split <;> simp_all <;> omega

private theorem sha3_absorb_foldl_valid (c : Sha3Ctx) (hvalid : c.Valid) (xs : List UInt8) :
    (xs.foldl sha3_absorb_byte c).Valid := by
  induction xs generalizing c with
  | nil => exact hvalid
  | cons b bs ih => exact ih (sha3_absorb_byte c b) (sha3_absorb_byte_valid c hvalid b)

private theorem sha3_absorb_byte_pos_mod (c : Sha3Ctx) (hvalid : c.Valid) (b : UInt8) :
    (sha3_absorb_byte c b).pos = (c.pos + 1) % 72 := by
  unfold sha3_absorb_byte Sha3Ctx.Valid at *
  dsimp only
  split
  · rename_i heq
    have : c.pos + 1 = 72 := by simpa using heq
    simp [this]
  · rename_i hne
    have : c.pos + 1 < 72 := by simp at hne; omega
    exact (Nat.mod_eq_of_lt this).symm

private theorem sha3_absorb_foldl_pos_mod (c : Sha3Ctx) (hvalid : c.Valid) (xs : List UInt8) :
    (xs.foldl sha3_absorb_byte c).pos = (c.pos + xs.length) % 72 := by
  induction xs generalizing c with
  | nil =>
    simp [Nat.mod_eq_of_lt hvalid]
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hv1 := sha3_absorb_byte_valid c hvalid b
    rw [ih (sha3_absorb_byte c b) hv1, sha3_absorb_byte_pos_mod c hvalid b]
    omega

private theorem sha3_absorb_byte_lt (s : KeccakState) (pos : Nat) (b : UInt8) (hlt : pos + 1 < 72) :
    sha3_absorb_byte { s := s, pos := pos } b = { s := keccak_xor_byte s pos b, pos := pos + 1 } := by
  unfold sha3_absorb_byte
  dsimp only
  have hne : (pos + 1 == 72) = false := by simp; omega
  simp [hne]

private theorem sha3_absorb_byte_at71 (s : KeccakState) (b : UInt8) :
    sha3_absorb_byte { s := s, pos := 71 } b =
      { s := keccak_f1600_c (keccak_xor_byte s 71 b), pos := 0 } := rfl

private theorem sha3_update_loop1_spec (c : Sha3Ctx) (p : List UInt8) :
    (sha3_update_loop1 c p).2.foldl sha3_absorb_byte (sha3_update_loop1 c p).1 =
      p.foldl sha3_absorb_byte c ∧
    ((sha3_update_loop1 c p).2 ≠ [] → (sha3_update_loop1 c p).1.pos = 0) := by
  induction p generalizing c with
  | nil =>
    simp [sha3_update_loop1]
  | cons b bs ih =>
    unfold sha3_update_loop1
    split
    · exact ih (sha3_absorb_byte c b)
    · rename_i hle
      constructor
      · rfl
      · intro _; dsimp only; omega

private theorem KeccakState.getLane_setLane_self (s : KeccakState) (k : Nat) (hk : k < 9) (v : UInt64) :
    (s.setLane k v).getLane k = v := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => cases s; rfl
  | _ + 9 => omega

private theorem KeccakState.setLane_setLane_self (s : KeccakState) (k : Nat) (hk : k < 9) (v w : UInt64) :
    (s.setLane k v).setLane k w = s.setLane k w := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => cases s; rfl
  | _ + 9 => omega

private theorem keccak_xor_byte_lane_off (s : KeccakState) (k j : Nat) (hj : j < 8) (b : UInt8) :
    keccak_xor_byte s (8 * k + j) b =
      s.setLane k (s.getLane k ^^^ (b.toUInt64 <<< UInt64.ofNat (8 * j))) := by
  unfold keccak_xor_byte
  have hl : (8 * k + j) >>> 3 = k := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hs : ((8 * k + j) &&& 7) * 8 = 8 * j := by
    have h7 : (7 : Nat) = 2 ^ 3 - 1 := rfl
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [hl, hs]

private theorem sha3_absorb_byte_lane_off (s : KeccakState) (k j : Nat) (hj : j < 8)
    (hlt : 8 * k + j + 1 < 72) (b : UInt8) :
    sha3_absorb_byte { s := s, pos := 8 * k + j } b =
      { s := s.setLane k (s.getLane k ^^^ (b.toUInt64 <<< UInt64.ofNat (8 * j))), pos := 8 * k + (j + 1) } := by
  rw [sha3_absorb_byte_lt s (8 * k + j) b hlt, keccak_xor_byte_lane_off s k j hj b]
  congr 1

/-- Absorbing 8 bytes into lane `k < 8` byte-by-byte equals XORing `rd_le64_bytes` into lane `k`. -/
private theorem foldl_8bytes_lane (s : KeccakState) (k : Nat) (hk : k < 8)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    [b0, b1, b2, b3, b4, b5, b6, b7].foldl sha3_absorb_byte { s := s, pos := 8 * k } =
      { s := s.setLane k (s.getLane k ^^^ rd_le64_bytes b0 b1 b2 b3 b4 b5 b6 b7), pos := 8 * k + 8 } := by
  conv => lhs; rw [List.foldl_cons, show 8 * k = 8 * k + 0 from by omega,
                   sha3_absorb_byte_lane_off _ k 0 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ k 1 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ k 2 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ k 3 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ k 4 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ k 5 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ k 6 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ k 7 (by omega) (by omega)]
  rw [List.foldl_nil]
  simp only [KeccakState.getLane_setLane_self _ k (by omega),
             KeccakState.setLane_setLane_self _ k (by omega)]
  exact congrArg (fun v => ({ s := s.setLane k v, pos := 8 * k + 8 } : Sha3Ctx))
    (xor_8bytes_eq_rd_le64 (s.getLane k) b0 b1 b2 b3 b4 b5 b6 b7)

/-- Absorbing the final 8 bytes (positions `64..71`, lane `8`) byte-by-byte XORs `rd_le64_bytes`
    into lane `8`, invokes `keccak_f1600_c`, and resets `pos = 0`. -/
private theorem foldl_8bytes_lane8 (s : KeccakState) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    [b0, b1, b2, b3, b4, b5, b6, b7].foldl sha3_absorb_byte { s := s, pos := 64 } =
      { s := keccak_f1600_c (s.setLane 8 (s.getLane 8 ^^^ rd_le64_bytes b0 b1 b2 b3 b4 b5 b6 b7)),
        pos := 0 } := by
  rw [List.foldl_cons, show (64 : Nat) = 8 * 8 + 0 from rfl,
      sha3_absorb_byte_lane_off _ 8 0 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ 8 1 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ 8 2 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ 8 3 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ 8 4 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ 8 5 (by omega) (by omega)]
  rw [List.foldl_cons, sha3_absorb_byte_lane_off _ 8 6 (by omega) (by omega)]
  rw [List.foldl_cons, show 8 * 8 + (6 + 1) = 71 from rfl, sha3_absorb_byte_at71, List.foldl_nil]
  rw [show (71 : Nat) = 8 * 8 + 7 from rfl, keccak_xor_byte_lane_off _ 8 7 (by omega)]
  simp only [KeccakState.getLane_setLane_self _ 8 (by omega),
             KeccakState.setLane_setLane_self _ 8 (by omega)]
  exact congrArg (fun v => ({ s := keccak_f1600_c (s.setLane 8 v), pos := 0 } : Sha3Ctx))
    (xor_8bytes_eq_rd_le64 (s.getLane 8) b0 b1 b2 b3 b4 b5 b6 b7)

private theorem split_8_bytes (xs : List UInt8) (hlen : 8 ≤ xs.length) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest,
      xs = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest ∧ rest.length = xs.length - 8 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl, by simp⟩

/-- Helper: absorbing one full 72-byte block byte-by-byte from `pos = 0` equals
    word-wise `keccak_xor_block72` followed by `keccak_f1600_c`. -/
theorem sha3_foldl_block72 (s : KeccakState) (blk : List UInt8) (hblk : blk.length = 72) :
    blk.foldl sha3_absorb_byte { s := s, pos := 0 } =
      { s := keccak_f1600_c (keccak_xor_block72 s blk), pos := 0 } := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, r0, hr0, hlr0⟩ := split_8_bytes blk (by omega)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, r1, hr1, hlr1⟩ := split_8_bytes r0 (by omega)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, r2, hr2, hlr2⟩ := split_8_bytes r1 (by omega)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, r3, hr3, hlr3⟩ := split_8_bytes r2 (by omega)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, r4, hr4, hlr4⟩ := split_8_bytes r3 (by omega)
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, r5, hr5, hlr5⟩ := split_8_bytes r4 (by omega)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, r6, hr6, hlr6⟩ := split_8_bytes r5 (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, r7, hr7, hlr7⟩ := split_8_bytes r6 (by omega)
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, r8, hr8, hlr8⟩ := split_8_bytes r7 (by omega)
  have hr8_nil : r8 = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hr8_nil; subst hr8; subst hr7; subst hr6; subst hr5; subst hr4; subst hr3; subst hr2; subst hr1; subst hr0
  have hcat :
      (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
       b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
       c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 ::
       d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 ::
       e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 ::
       f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7 ::
       g0 :: g1 :: g2 :: g3 :: g4 :: g5 :: g6 :: g7 ::
       h0 :: h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: h7 ::
       i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: []) =
      [a0, a1, a2, a3, a4, a5, a6, a7] ++
      [b0, b1, b2, b3, b4, b5, b6, b7] ++
      [c0, c1, c2, c3, c4, c5, c6, c7] ++
      [d0, d1, d2, d3, d4, d5, d6, d7] ++
      [e0, e1, e2, e3, e4, e5, e6, e7] ++
      [f0, f1, f2, f3, f4, f5, f6, f7] ++
      [g0, g1, g2, g3, g4, g5, g6, g7] ++
      [h0, h1, h2, h3, h4, h5, h6, h7] ++
      [i0, i1, i2, i3, i4, i5, i6, i7] := rfl
  rw [hcat]
  simp only [List.foldl_append]
  rw [foldl_8bytes_lane s 0 (by omega),
      foldl_8bytes_lane _ 1 (by omega),
      foldl_8bytes_lane _ 2 (by omega),
      foldl_8bytes_lane _ 3 (by omega),
      foldl_8bytes_lane _ 4 (by omega),
      foldl_8bytes_lane _ 5 (by omega),
      foldl_8bytes_lane _ 6 (by omega),
      foldl_8bytes_lane _ 7 (by omega),
      foldl_8bytes_lane8]
  cases s
  rfl

private theorem sha3_update_loop2_spec_aux (n : Nat) :
    ∀ (s : KeccakState) (xs : List UInt8), xs.length / 72 = n →
      (sha3_update_loop2 s xs).2.length < 72 ∧
      (sha3_update_loop2 s xs).2.foldl sha3_absorb_byte { s := (sha3_update_loop2 s xs).1, pos := 0 } =
        xs.foldl sha3_absorb_byte { s := s, pos := 0 } := by
  induction n with
  | zero =>
    intro s xs hdiv
    have hlt : xs.length < 72 := by omega
    rw [sha3_update_loop2_lt s xs hlt]
    exact ⟨hlt, rfl⟩
  | succ k ih =>
    intro s xs hdiv
    have h72 : 72 ≤ xs.length := by omega
    have htlen : (xs.take 72).length = 72 := by simp [List.length_take]; omega
    rw [sha3_update_loop2_ge s xs h72]
    have hih := ih (keccak_f1600_c (keccak_xor_block72 s (xs.take 72))) (xs.drop 72)
      (by simp [List.length_drop]; omega)
    refine ⟨hih.1, ?_⟩
    rw [hih.2]
    have hsplit : xs = xs.take 72 ++ xs.drop 72 := (List.take_append_drop 72 xs).symm
    conv => rhs; rw [hsplit]
    rw [List.foldl_append, sha3_foldl_block72 s (xs.take 72) htlen]

private theorem sha3_update_loop2_spec (s : KeccakState) (xs : List UInt8) :
    (sha3_update_loop2 s xs).2.length < 72 ∧
    (sha3_update_loop2 s xs).2.foldl sha3_absorb_byte { s := (sha3_update_loop2 s xs).1, pos := 0 } =
      xs.foldl sha3_absorb_byte { s := s, pos := 0 } :=
  sha3_update_loop2_spec_aux (xs.length / 72) s xs rfl

private theorem sha3_update_loop3_spec (c : Sha3Ctx) (xs : List UInt8) (hfit : c.pos + xs.length < 72) :
    sha3_update_loop3 c xs = xs.foldl sha3_absorb_byte c := by
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    simp only [sha3_update_loop3, List.foldl_cons, sha3_absorb_byte]
    have hne : (c.pos + 1 == 72) = false := by
      simp at hfit ⊢; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih { s := keccak_xor_byte c.s c.pos b, pos := c.pos + 1 } (by dsimp only; simp at hfit; omega)

/-- Master characterization: `sha3_update` (exact 3-loop mirror of `hash.c`) equals byte-by-byte fold. -/
theorem sha3_update_eq_foldl (c : Sha3Ctx) (p : List UInt8) :
    sha3_update c p = p.foldl sha3_absorb_byte c := by
  unfold sha3_update
  have h1 := sha3_update_loop1_spec c p
  generalize hres1 : sha3_update_loop1 c p = pair1 at h1 ⊢
  rcases pair1 with ⟨c1, rest1⟩
  dsimp only at h1 ⊢
  rcases h1 with ⟨h1_fold, h1_pos⟩
  cases rest1 with
  | nil =>
    simpa using h1_fold
  | cons b bs =>
    have hc1_pos : c1.pos = 0 := h1_pos (by simp)
    have h2 := sha3_update_loop2_spec c1.s (b :: bs)
    generalize hres2 : sha3_update_loop2 c1.s (b :: bs) = pair2 at h2 ⊢
    rcases pair2 with ⟨s2, rest2⟩
    dsimp only at h2 ⊢
    rcases h2 with ⟨h2_lt, h2_fold⟩
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [sha3_update_loop3_spec { s := s2, pos := 0 } rest2 (by simpa using h2_lt)]
    rw [h2_fold]
    have hc1_eq : ({ s := c1.s, pos := 0 } : Sha3Ctx) = c1 := by
      cases c1; simp_all
    rw [hc1_eq, h1_fold]

theorem sha3_update_valid (c : Sha3Ctx) (hvalid : c.Valid) (p : List UInt8) :
    (sha3_update c p).Valid := by
  rw [sha3_update_eq_foldl c p]
  exact sha3_absorb_foldl_valid c hvalid p

theorem sha3_update_empty (c : Sha3Ctx) :
    sha3_update c [] = c := by
  rw [sha3_update_eq_foldl c []]
  rfl

/-- Chunking invariance for `sha3_update`: arbitrary split `xs ++ ys` equals one call (unconditional!). -/
theorem sha3_update_append (c : Sha3Ctx) (xs ys : List UInt8) :
    sha3_update (sha3_update c xs) ys = sha3_update c (xs ++ ys) := by
  rw [sha3_update_eq_foldl c xs, sha3_update_eq_foldl _ ys, sha3_update_eq_foldl c (xs ++ ys),
      List.foldl_append]

/-- Multi-chunk invariance for `sha3_update` (unconditional!). -/
theorem sha3_update_chunks (c : Sha3Ctx) (chunks : List (List UInt8)) :
    chunks.foldl sha3_update c = sha3_update c chunks.flatten := by
  induction chunks generalizing c with
  | nil =>
    simp [sha3_update_empty]
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.flatten_cons]
    rw [ih (sha3_update c hd), sha3_update_append c hd tl.flatten]

/-- Helper: XORing a zero byte leaves `KeccakState` unchanged. -/
private theorem keccak_xor_byte_zero (s : KeccakState) (pos : Nat) :
    keccak_xor_byte s pos 0 = s := by
  unfold keccak_xor_byte
  dsimp only
  have hsh : ((0 : UInt8).toUInt64 <<< UInt64.ofNat ((pos &&& 7) * 8)) = 0 := by
    apply UInt64.toNat_inj.mp
    simp
  rw [hsh, UInt64.xor_zero]
  cases s
  cases (pos >>> 3) with
  | zero => rfl
  | succ n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
    | _ + 24 => rfl

/-- Absorbing `k` zero bytes without crossing the 72-byte rate boundary only increments `pos`. -/
private theorem sha3_absorb_zeros (s : KeccakState) (pos k : Nat) (hfit : pos + k < 72) :
    (List.replicate k (0 : UInt8)).foldl sha3_absorb_byte { s := s, pos := pos } =
      { s := s, pos := pos + k } := by
  induction k generalizing pos with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    rw [sha3_absorb_byte_lt s pos 0 (by omega), keccak_xor_byte_zero]
    rw [ih (pos + 1) (by omega)]
    congr 1; omega

/-- Helper: `sha3_absorb_blocks_fips` over a multiple-of-72 byte list equals `foldl sha3_absorb_byte`. -/
private theorem sha3_absorb_blocks_fips_eq_foldl_aux (n : Nat) :
    ∀ (s : KeccakState) (xs : List UInt8), xs.length / 72 = n → xs.length % 72 = 0 →
      sha3_absorb_blocks_fips s xs = (xs.foldl sha3_absorb_byte { s := s, pos := 0 }).s := by
  induction n with
  | zero =>
    intro s xs hdiv hmod
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [sha3_absorb_blocks_fips_lt s [] (by decide)]
    rfl
  | succ k ih =>
    intro s xs hdiv hmod
    have h72 : 72 ≤ xs.length := by omega
    have htlen : (xs.take 72).length = 72 := by simp [List.length_take]; omega
    have hdmod : (xs.drop 72).length % 72 = 0 := by simp [List.length_drop]; omega
    rw [sha3_absorb_blocks_fips_ge s xs h72]
    rw [ih _ _ (by simp [List.length_drop]; omega) hdmod]
    have hsplit : xs = xs.take 72 ++ xs.drop 72 := (List.take_append_drop 72 xs).symm
    conv => rhs; rw [hsplit]
    rw [List.foldl_append, sha3_foldl_block72 s (xs.take 72) htlen, keccak_f1600_c_eq_fips]

private theorem sha3_absorb_blocks_fips_eq_foldl (s : KeccakState) (xs : List UInt8)
    (hmod : xs.length % 72 = 0) :
    sha3_absorb_blocks_fips s xs = (xs.foldl sha3_absorb_byte { s := s, pos := 0 }).s :=
  sha3_absorb_blocks_fips_eq_foldl_aux (xs.length / 72) s xs rfl hmod

private theorem keccak_xor_byte_71 (s : KeccakState) (b : UInt8) :
    keccak_xor_byte s 71 b = { s with l8 := s.l8 ^^^ (b.toUInt64 <<< 56) } := by
  rw [show (71 : Nat) = 8 * 8 + 7 from rfl, keccak_xor_byte_lane_off s 8 7 (by omega)]
  cases s
  rfl

private theorem sha3_final_eq_foldl_pad (c : Sha3Ctx) (len : Nat) (hc_pos : c.pos = len % 72) :
    sha3_final c = sha3_squeeze64 ((sha3_512_pad_suffix len).foldl sha3_absorb_byte c).s := by
  unfold sha3_final sha3_512_pad_suffix
  dsimp only
  congr 1
  by_cases h71 : len % 72 < 71
  · simp only [h71, ↓reduceIte, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep1 : sha3_absorb_byte c 0x06 = { s := keccak_xor_byte c.s c.pos 0x06, pos := c.pos + 1 } := by
      cases c; exact sha3_absorb_byte_lt _ _ 0x06 (by simp at hc_pos ⊢; omega)
    rw [hstep1]
    have hzeros := sha3_absorb_zeros (keccak_xor_byte c.s c.pos 0x06) (c.pos + 1) (70 - len % 72) (by omega)
    rw [hzeros]
    have hpos71 : c.pos + 1 + (70 - len % 72) = 71 := by omega
    rw [hpos71, sha3_absorb_byte_at71]
    dsimp only
    apply congrArg keccak_f1600_c
    rw [keccak_xor_byte_71]
  · have hpos71 : c.pos = 71 := by omega
    simp only [h71, ↓reduceIte, List.foldl_cons, List.foldl_nil]
    cases c with
    | mk cs cpos =>
      simp only at hpos71
      subst hpos71
      rw [sha3_absorb_byte_at71]
      dsimp only
      apply congrArg keccak_f1600_c
      rw [keccak_xor_byte_71 cs 0x06, keccak_xor_byte_71 cs 0x86]
      dsimp only
      rw [xor_0x06_0x80_eq_0x86]

/-- Unconditional FIPS 202 SHA3-512 streaming equivalence for ALL `msg : List UInt8`! -/
theorem sha3_streaming_equiv (msg : List UInt8) :
    sha3_final (sha3_update sha3_init msg) = sha3_512_spec msg := by
  rw [sha3_update_eq_foldl sha3_init msg]
  unfold sha3_512_spec
  rw [sha3_absorb_blocks_fips_eq_foldl KeccakState.zero (sha3_512_pad msg) (sha3_512_pad_length_mod72 msg)]
  unfold sha3_512_pad
  rw [List.foldl_append]
  have hc_pos : (msg.foldl sha3_absorb_byte sha3_init).pos = msg.length % 72 := by
    have := sha3_absorb_foldl_pos_mod sha3_init sha3_init_valid msg
    simpa [sha3_init] using this
  exact sha3_final_eq_foldl_pad (msg.foldl sha3_absorb_byte sha3_init) msg.length hc_pos

/-- Unconditional multi-chunk SHA3-512 streaming equivalence against FIPS 202. -/
theorem sha3_streaming_chunks_equiv (chunks : List (List UInt8)) :
    sha3_final (chunks.foldl sha3_update sha3_init) = sha3_512_spec chunks.flatten := by
  rw [sha3_update_chunks sha3_init chunks, sha3_streaming_equiv chunks.flatten]

/-! ## Section 6: Dual-Family Domain-Separated `Hv2` (`core/seed/hash.c` lines 145-160) -/

/-- Pure mathematical dual-family domain-separated hash specification:
    `hv2_spec(tag, msg) = sha512_spec(tag ++ msg) ++ sha3_512_spec(tag ++ msg)` (128 bytes). -/
def hv2_spec (tag msg : List UInt8) : List UInt8 :=
  sha512_spec (tag ++ msg) ++ sha3_512_spec (tag ++ msg)

/-- Dual-family spec with 64-bit SHA-512 byte counter (`uint64_t nb`). -/
def hv2_spec_u64 (tag msg : List UInt8) : List UInt8 :=
  sha512_spec_u64 (tag ++ msg) ++ sha3_512_spec (tag ++ msg)

/-- Exact streaming state mirror of `HashV2` in `core/seed/hash.h`. -/
structure Hv2Ctx where
  s512 : Sha512Ctx
  s3   : Sha3Ctx
deriving DecidableEq, Repr

def Hv2Ctx.Valid (h : Hv2Ctx) : Prop := h.s512.Valid ∧ h.s3.Valid

/-- Exact mirror of `hv2_init` in `core/seed/hash.c`. -/
def hv2_init (tag : List UInt8) : Hv2Ctx :=
  if tag.isEmpty then
    { s512 := sha512_init, s3 := sha3_init }
  else
    { s512 := sha512_update sha512_init tag, s3 := sha3_update sha3_init tag }

/-- Exact mirror of `hv2_update` in `core/seed/hash.c`. -/
def hv2_update (h : Hv2Ctx) (p : List UInt8) : Hv2Ctx :=
  if p.isEmpty then
    h
  else
    { s512 := sha512_update h.s512 p, s3 := sha3_update h.s3 p }

/-- Exact mirror of `hv2_final` in `core/seed/hash.c`. -/
def hv2_final (h : Hv2Ctx) : List UInt8 :=
  sha512_final h.s512 ++ sha3_final h.s3

/-- Exact mirror of `hv2_hash` in `core/seed/hash.c`. -/
def hv2_hash (tag p : List UInt8) : List UInt8 :=
  hv2_final (hv2_update (hv2_init tag) p)

theorem hv2_init_eq (tag : List UInt8) :
    hv2_init tag = { s512 := sha512_update sha512_init tag, s3 := sha3_update sha3_init tag } := by
  unfold hv2_init
  cases tag with
  | nil => simp [sha512_update_empty sha512_init sha512_init_valid, sha3_update_empty]
  | cons _ _ => rfl

theorem hv2_update_eq (h : Hv2Ctx) (hv : h.Valid) (p : List UInt8) :
    hv2_update h p = { s512 := sha512_update h.s512 p, s3 := sha3_update h.s3 p } := by
  unfold hv2_update
  cases p with
  | nil =>
    cases h
    simp [sha512_update_empty _ hv.1, sha3_update_empty]
  | cons _ _ => rfl

theorem hv2_init_valid (tag : List UInt8) : (hv2_init tag).Valid := by
  rw [hv2_init_eq]
  exact ⟨sha512_update_valid _ sha512_init_valid tag, sha3_update_valid _ sha3_init_valid tag⟩

theorem hv2_update_valid (h : Hv2Ctx) (hv : h.Valid) (p : List UInt8) :
    (hv2_update h p).Valid := by
  rw [hv2_update_eq h hv p]
  exact ⟨sha512_update_valid _ hv.1 p, sha3_update_valid _ hv.2 p⟩

theorem hv2_update_empty (h : Hv2Ctx) : hv2_update h [] = h := rfl

/-- Chunking invariance for `hv2_update`. -/
theorem hv2_update_append (h : Hv2Ctx) (hv : h.Valid) (xs ys : List UInt8) :
    hv2_update (hv2_update h xs) ys = hv2_update h (xs ++ ys) := by
  have hv1 := hv2_update_valid h hv xs
  rw [hv2_update_eq _ hv1 ys, hv2_update_eq h hv xs, hv2_update_eq h hv (xs ++ ys)]
  simp only [sha512_update_append _ hv.1 xs ys, sha3_update_append _ xs ys]

/-- Multi-call chunking invariance for `hv2_update`. -/
theorem hv2_update_chunks (h : Hv2Ctx) (hv : h.Valid) (chunks : List (List UInt8)) :
    chunks.foldl hv2_update h = hv2_update h chunks.flatten := by
  induction chunks generalizing h with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.flatten_cons]
    have hv1 := hv2_update_valid h hv hd
    rw [ih (hv2_update h hd) hv1, hv2_update_append h hv hd tl.flatten]

/-- Unconditional `hv2` streaming equivalence (matching `uint64_t nb` counter semantics). -/
theorem hv2_streaming_equiv_u64 (tag msg : List UInt8) :
    hv2_final (hv2_update (hv2_init tag) msg) = hv2_spec_u64 tag msg := by
  have hv := hv2_init_valid tag
  rw [hv2_update_eq _ hv msg, hv2_init_eq tag]
  unfold hv2_final hv2_spec_u64
  simp only [sha512_update_append _ sha512_init_valid tag msg,
             sha3_update_append _ tag msg,
             sha512_streaming_equiv_u64 (tag ++ msg),
             sha3_streaming_equiv (tag ++ msg)]

/-- Unconditional multi-call `hv2` streaming equivalence (matching `uint64_t nb` counter semantics). -/
theorem hv2_streaming_chunks_equiv_u64 (tag : List UInt8) (chunks : List (List UInt8)) :
    hv2_final (chunks.foldl hv2_update (hv2_init tag)) = hv2_spec_u64 tag chunks.flatten := by
  rw [hv2_update_chunks (hv2_init tag) (hv2_init_valid tag) chunks,
      hv2_streaming_equiv_u64 tag chunks.flatten]

/-- Top-level streaming equivalence: `hv2_final (hv2_update (hv2_init tag) msg) = hv2_spec tag msg`
    (exact FIPS 180-4 SHA-512 ++ FIPS 202 SHA3-512) for all `tag, msg` within `uint64_t nb` range. -/
theorem hv2_streaming_equiv (tag msg : List UInt8) (hbound : tag.length + msg.length < 2 ^ 64) :
    hv2_final (hv2_update (hv2_init tag) msg) = hv2_spec tag msg := by
  rw [hv2_streaming_equiv_u64 tag msg]
  unfold hv2_spec_u64 hv2_spec
  rw [sha512_spec_u64_eq_spec (tag ++ msg) (by simp; omega)]

/-- Top-level multi-call streaming equivalence for arbitrary `hv2_update` chunk sequences. -/
theorem hv2_streaming_chunks_equiv (tag : List UInt8) (chunks : List (List UInt8))
    (hbound : tag.length + chunks.flatten.length < 2 ^ 64) :
    hv2_final (chunks.foldl hv2_update (hv2_init tag)) = hv2_spec tag chunks.flatten := by
  rw [hv2_update_chunks (hv2_init tag) (hv2_init_valid tag) chunks,
      hv2_streaming_equiv tag chunks.flatten hbound]

/-- Top-level one-shot `hv2_hash` equivalence. -/
theorem hv2_hash_eq_spec (tag msg : List UInt8) (hbound : tag.length + msg.length < 2 ^ 64) :
    hv2_hash tag msg = hv2_spec tag msg :=
  hv2_streaming_equiv tag msg hbound

/-- Output length theorems: `hv2` always emits exactly 128 bytes (64 SHA-512 + 64 SHA3-512). -/
theorem hv2_spec_length (tag msg : List UInt8) : (hv2_spec tag msg).length = 128 := by
  simp [hv2_spec, sha512_spec_length, sha3_512_spec_length]

theorem hv2_final_length (h : Hv2Ctx) : (hv2_final h).length = 128 := by
  simp [hv2_final, sha512_final_length, sha3_final_length]

/-- Domain-separation tagging properties. -/
theorem hv2_domain_separation_concat (tag msg : List UInt8) :
    hv2_spec tag msg = hv2_spec [] (tag ++ msg) := by
  simp [hv2_spec]

theorem hv2_domain_separation_split (tag1 tag2 msg : List UInt8) :
    hv2_spec (tag1 ++ tag2) msg = hv2_spec tag1 (tag2 ++ msg) := by
  simp [hv2_spec, List.append_assoc]

/-- Equal-length distinct domain tags partition input preimages into disjoint domains. -/
theorem hv2_tag_prefix_injective (tag1 tag2 msg1 msg2 : List UInt8)
    (hlen : tag1.length = tag2.length) (hne : tag1 ≠ tag2) :
    tag1 ++ msg1 ≠ tag2 ++ msg2 := by
  intro heq
  have ht1 : (tag1 ++ msg1).take tag1.length = tag1 := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have ht2 : (tag2 ++ msg2).take tag1.length = tag2 := by
    rw [hlen, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  apply hne
  calc
    tag1 = (tag1 ++ msg1).take tag1.length := ht1.symm
    _ = (tag2 ++ msg2).take tag1.length := by rw [heq]
    _ = tag2 := ht2

/-- Dual-family collision resistance reduction: any `hv2_spec` collision requires simultaneous
    collisions in BOTH FIPS 180-4 SHA-512 AND FIPS 202 SHA3-512. -/
theorem hv2_collision_implies_dual_collision (tag1 msg1 tag2 msg2 : List UInt8)
    (hcol : hv2_spec tag1 msg1 = hv2_spec tag2 msg2) :
    sha512_spec (tag1 ++ msg1) = sha512_spec (tag2 ++ msg2) ∧
    sha3_512_spec (tag1 ++ msg1) = sha3_512_spec (tag2 ++ msg2) := by
  unfold hv2_spec at hcol
  have hlen : (sha512_spec (tag1 ++ msg1)).length = (sha512_spec (tag2 ++ msg2)).length := by
    rw [sha512_spec_length, sha512_spec_length]
  exact List.append_inj hcol hlen

/-- Cross-domain collision reduction: colliding two distinct equal-length domain tags yields
    distinct preimages that collide simultaneously in both SHA-512 and SHA3-512. -/
theorem hv2_cross_tag_collision_implies_dual_collision (tag1 tag2 msg1 msg2 : List UInt8)
    (hlen : tag1.length = tag2.length) (hne : tag1 ≠ tag2)
    (hcol : hv2_spec tag1 msg1 = hv2_spec tag2 msg2) :
    tag1 ++ msg1 ≠ tag2 ++ msg2 ∧
    sha512_spec (tag1 ++ msg1) = sha512_spec (tag2 ++ msg2) ∧
    sha3_512_spec (tag1 ++ msg1) = sha3_512_spec (tag2 ++ msg2) :=
  ⟨hv2_tag_prefix_injective tag1 tag2 msg1 msg2 hlen hne,
   hv2_collision_implies_dual_collision tag1 msg1 tag2 msg2 hcol⟩

/-! ## Section 7: Kernel-Verified NIST FIPS 180-4 & FIPS 202 Test Vectors -/

/-- Exact ASCII test vector inputs. -/
def vec_abc : List UInt8 := [0x61, 0x62, 0x63]

/-- Official NIST 112-byte (896-bit) multi-block vector `m896`:
    `"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"`. -/
def vec_m896 : List UInt8 :=
  [ 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68,
    0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69,
    0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a,
    0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b,
    0x65, 0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c,
    0x66, 0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d,
    0x67, 0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e,
    0x68, 0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f,
    0x69, 0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70,
    0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71,
    0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72,
    0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73,
    0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74,
    0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75 ]

def vec_71a : List UInt8 := List.replicate 71 0x61
def vec_72a : List UInt8 := List.replicate 72 0x61
def vec_TAG : List UInt8 := [0x54, 0x41, 0x47]

theorem vec_m896_length : vec_m896.length = 112 := rfl
theorem vec_71a_length  : vec_71a.length = 71 := rfl
theorem vec_72a_length  : vec_72a.length = 72 := rfl

/-- Expected FIPS 180-4 SHA-512("") digest. -/
def exp_sha512_empty : List UInt8 :=
  [ 0xcf, 0x83, 0xe1, 0x35, 0x7e, 0xef, 0xb8, 0xbd, 0xf1, 0x54, 0x28, 0x50, 0xd6, 0x6d, 0x80, 0x07,
    0xd6, 0x20, 0xe4, 0x05, 0x0b, 0x57, 0x15, 0xdc, 0x83, 0xf4, 0xa9, 0x21, 0xd3, 0x6c, 0xe9, 0xce,
    0x47, 0xd0, 0xd1, 0x3c, 0x5d, 0x85, 0xf2, 0xb0, 0xff, 0x83, 0x18, 0xd2, 0x87, 0x7e, 0xec, 0x2f,
    0x63, 0xb9, 0x31, 0xbd, 0x47, 0x41, 0x7a, 0x81, 0xa5, 0x38, 0x32, 0x7a, 0xf9, 0x27, 0xda, 0x3e ]

/-- Expected FIPS 180-4 SHA-512("abc") digest. -/
def exp_sha512_abc : List UInt8 :=
  [ 0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41, 0x31,
    0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2, 0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a,
    0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba, 0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd,
    0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e, 0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f ]

/-- Expected FIPS 180-4 SHA-512(m896) digest (112-byte 2-block threshold). -/
def exp_sha512_m896 : List UInt8 :=
  [ 0x8e, 0x95, 0x9b, 0x75, 0xda, 0xe3, 0x13, 0xda, 0x8c, 0xf4, 0xf7, 0x28, 0x14, 0xfc, 0x14, 0x3f,
    0x8f, 0x77, 0x79, 0xc6, 0xeb, 0x9f, 0x7f, 0xa1, 0x72, 0x99, 0xae, 0xad, 0xb6, 0x88, 0x90, 0x18,
    0x50, 0x1d, 0x28, 0x9e, 0x49, 0x00, 0xf7, 0xe4, 0x33, 0x1b, 0x99, 0xde, 0xc4, 0xb5, 0x43, 0x3a,
    0xc7, 0xd3, 0x29, 0xee, 0xb6, 0xdd, 0x26, 0x54, 0x5e, 0x96, 0xe5, 0x5b, 0x87, 0x4b, 0xe9, 0x09 ]

/-- Expected FIPS 202 SHA3-512("") digest. -/
def exp_sha3_empty : List UInt8 :=
  [ 0xa6, 0x9f, 0x73, 0xcc, 0xa2, 0x3a, 0x9a, 0xc5, 0xc8, 0xb5, 0x67, 0xdc, 0x18, 0x5a, 0x75, 0x6e,
    0x97, 0xc9, 0x82, 0x16, 0x4f, 0xe2, 0x58, 0x59, 0xe0, 0xd1, 0xdc, 0xc1, 0x47, 0x5c, 0x80, 0xa6,
    0x15, 0xb2, 0x12, 0x3a, 0xf1, 0xf5, 0xf9, 0x4c, 0x11, 0xe3, 0xe9, 0x40, 0x2c, 0x3a, 0xc5, 0x58,
    0xf5, 0x00, 0x19, 0x9d, 0x95, 0xb6, 0xd3, 0xe3, 0x01, 0x75, 0x85, 0x86, 0x28, 0x1d, 0xcd, 0x26 ]

/-- Expected FIPS 202 SHA3-512("abc") digest. -/
def exp_sha3_abc : List UInt8 :=
  [ 0xb7, 0x51, 0x85, 0x0b, 0x1a, 0x57, 0x16, 0x8a, 0x56, 0x93, 0xcd, 0x92, 0x4b, 0x6b, 0x09, 0x6e,
    0x08, 0xf6, 0x21, 0x82, 0x74, 0x44, 0xf7, 0x0d, 0x88, 0x4f, 0x5d, 0x02, 0x40, 0xd2, 0x71, 0x2e,
    0x10, 0xe1, 0x16, 0xe9, 0x19, 0x2a, 0xf3, 0xc9, 0x1a, 0x7e, 0xc5, 0x76, 0x47, 0xe3, 0x93, 0x40,
    0x57, 0x34, 0x0b, 0x4c, 0xf4, 0x08, 0xd5, 0xa5, 0x65, 0x92, 0xf8, 0x27, 0x4e, 0xec, 0x53, 0xf0 ]

/-- Expected FIPS 202 SHA3-512("a" * 71) digest (single-byte `0x86` pad boundary). -/
def exp_sha3_71a : List UInt8 :=
  [ 0x07, 0x0f, 0xaf, 0x98, 0xd2, 0xa8, 0xfd, 0xdf, 0x8e, 0xd8, 0x86, 0x40, 0x87, 0x44, 0xdc, 0x06,
    0x45, 0x60, 0x96, 0xc2, 0xe0, 0x45, 0xf2, 0x6f, 0x3c, 0x7b, 0x01, 0x05, 0x30, 0xe6, 0xbb, 0xb3,
    0xdb, 0x53, 0x5a, 0x54, 0xd6, 0x36, 0x85, 0x6f, 0x4e, 0x0e, 0x1e, 0x98, 0x24, 0x61, 0xcb, 0x9a,
    0x7e, 0x8e, 0x57, 0xff, 0x88, 0x95, 0xcf, 0xf1, 0x61, 0x9a, 0xf9, 0xf0, 0xe4, 0x86, 0xe2, 0x8c ]

/-- Expected FIPS 202 SHA3-512("a" * 72) digest (exact 72-byte rate boundary -> 2 permutations). -/
def exp_sha3_72a : List UInt8 :=
  [ 0xa8, 0xae, 0x72, 0x2a, 0x78, 0xe1, 0x0c, 0xbb, 0xc4, 0x13, 0x88, 0x6c, 0x02, 0xeb, 0x5b, 0x36,
    0x9a, 0x03, 0xf6, 0x56, 0x00, 0x84, 0xaf, 0xf5, 0x66, 0xbd, 0x59, 0x7b, 0xb7, 0xad, 0x8c, 0x1c,
    0xcd, 0x86, 0xe8, 0x12, 0x96, 0x85, 0x23, 0x59, 0xbf, 0x2f, 0xad, 0xdb, 0x51, 0x53, 0xc0, 0xa7,
    0x44, 0x57, 0x22, 0x98, 0x78, 0x75, 0xe7, 0x42, 0x87, 0xad, 0xac, 0x21, 0xad, 0xeb, 0xe9, 0x52 ]

/-- Expected FIPS 202 SHA3-512(m896) digest (112 bytes -> 2 permutations). -/
def exp_sha3_m896 : List UInt8 :=
  [ 0xaf, 0xeb, 0xb2, 0xef, 0x54, 0x2e, 0x65, 0x79, 0xc5, 0x0c, 0xad, 0x06, 0xd2, 0xe5, 0x78, 0xf9,
    0xf8, 0xdd, 0x68, 0x81, 0xd7, 0xdc, 0x82, 0x4d, 0x26, 0x36, 0x0f, 0xee, 0xbf, 0x18, 0xa4, 0xfa,
    0x73, 0xe3, 0x26, 0x11, 0x22, 0x94, 0x8e, 0xfc, 0xfd, 0x49, 0x2e, 0x74, 0xe8, 0x2e, 0x21, 0x89,
    0xed, 0x0f, 0xb4, 0x40, 0xd1, 0x87, 0xf3, 0x82, 0x27, 0x0c, 0xb4, 0x55, 0xf2, 0x1d, 0xd1, 0x85 ]

/-- Expected `hv2_spec("TAG", "abc")` 128-byte digest. -/
def exp_hv2_TAG_abc : List UInt8 :=
  [ 0xdd, 0x56, 0xd3, 0xac, 0x15, 0x03, 0xf8, 0x94, 0x5f, 0xde, 0x7e, 0xd5, 0xa8, 0xc2, 0xa3, 0x72,
    0xc3, 0xd2, 0x54, 0xa8, 0xba, 0x87, 0x2d, 0xcc, 0x60, 0xf7, 0x84, 0x45, 0x1c, 0xa3, 0x11, 0x68,
    0xa0, 0x93, 0x19, 0x93, 0xc1, 0x3b, 0xe9, 0x1e, 0xc8, 0xd4, 0x16, 0x7e, 0x65, 0xa1, 0x58, 0x11,
    0x98, 0x48, 0xe5, 0x20, 0x46, 0x7c, 0x22, 0x2a, 0xf9, 0xdf, 0x07, 0x40, 0x38, 0xea, 0x9d, 0xe6,
    0x32, 0xef, 0x9b, 0xe0, 0x31, 0x19, 0x24, 0x13, 0xed, 0xc8, 0xe7, 0x4f, 0xd8, 0x75, 0x81, 0xab,
    0xb4, 0xd8, 0xc8, 0xae, 0xbe, 0x88, 0xc5, 0x21, 0x09, 0x24, 0x16, 0x57, 0xcc, 0x80, 0xe0, 0x9d,
    0xc9, 0xe9, 0x6e, 0xb2, 0x56, 0x52, 0x83, 0x7f, 0x8b, 0x18, 0x60, 0xec, 0x05, 0x24, 0x5d, 0xf8,
    0xb7, 0xc0, 0x19, 0xd1, 0x45, 0xde, 0x28, 0x6c, 0xea, 0x56, 0x23, 0xc5, 0x61, 0x08, 0x3a, 0x1e ]

set_option maxRecDepth 4096 in
theorem sha512_nist_empty : sha512_spec [] = exp_sha512_empty := by decide

set_option maxRecDepth 4096 in
theorem sha512_nist_abc   : sha512_spec vec_abc = exp_sha512_abc := by decide

set_option maxRecDepth 4096 in
theorem sha512_nist_m896  : sha512_spec vec_m896 = exp_sha512_m896 := by decide

theorem sha512_c_nist_empty : sha512_final (sha512_update sha512_init []) = exp_sha512_empty := by
  rw [sha512_streaming_equiv [] (by decide)]; exact sha512_nist_empty

theorem sha512_c_nist_abc : sha512_final (sha512_update sha512_init vec_abc) = exp_sha512_abc := by
  rw [sha512_streaming_equiv vec_abc (by decide)]; exact sha512_nist_abc

theorem sha512_c_nist_m896 : sha512_final (sha512_update sha512_init vec_m896) = exp_sha512_m896 := by
  rw [sha512_streaming_equiv vec_m896 (by decide)]; exact sha512_nist_m896

theorem sha3_512_nist_empty       : sha3_512_spec [] = exp_sha3_empty := by decide
theorem sha3_512_nist_abc         : sha3_512_spec vec_abc = exp_sha3_abc := by decide

set_option maxRecDepth 4096 in
theorem sha3_512_boundary_71b     : sha3_512_spec vec_71a = exp_sha3_71a := by decide

set_option maxRecDepth 4096 in
theorem sha3_512_boundary_72b     : sha3_512_spec vec_72a = exp_sha3_72a := by decide

set_option maxRecDepth 4096 in
theorem sha3_512_nist_m896        : sha3_512_spec vec_m896 = exp_sha3_m896 := by decide

theorem sha3_512_c_nist_empty : sha3_final (sha3_update sha3_init []) = exp_sha3_empty := by
  rw [sha3_streaming_equiv []]; exact sha3_512_nist_empty

theorem sha3_512_c_nist_abc : sha3_final (sha3_update sha3_init vec_abc) = exp_sha3_abc := by
  rw [sha3_streaming_equiv vec_abc]; exact sha3_512_nist_abc

theorem sha3_512_c_boundary_71b : sha3_final (sha3_update sha3_init vec_71a) = exp_sha3_71a := by
  rw [sha3_streaming_equiv vec_71a]; exact sha3_512_boundary_71b

theorem sha3_512_c_boundary_72b : sha3_final (sha3_update sha3_init vec_72a) = exp_sha3_72a := by
  rw [sha3_streaming_equiv vec_72a]; exact sha3_512_boundary_72b

theorem sha3_512_c_nist_m896 : sha3_final (sha3_update sha3_init vec_m896) = exp_sha3_m896 := by
  rw [sha3_streaming_equiv vec_m896]; exact sha3_512_nist_m896

set_option maxRecDepth 4096 in
theorem hv2_vector_TAG_abc :
    hv2_final (hv2_update (hv2_init vec_TAG) vec_abc) = exp_hv2_TAG_abc := by
  rw [hv2_streaming_equiv vec_TAG vec_abc (by decide)]
  decide

end SeedProofs.Hash

/-! ## Section 8: Explicit `#print axioms` Audit on Every Top-Level Theorem -/

#print axioms SeedProofs.Hash.sha512_schedule_recurrence
#print axioms SeedProofs.Hash.sha512_update_append
#print axioms SeedProofs.Hash.sha512_update_chunks
#print axioms SeedProofs.Hash.sha512_streaming_equiv_u64
#print axioms SeedProofs.Hash.sha512_streaming_equiv
#print axioms SeedProofs.Hash.sha512_streaming_chunks_equiv
#print axioms SeedProofs.Hash.keccak_rho_pi_shifts_in_range
#print axioms SeedProofs.Hash.keccak_rc_lfsr_eq_table
#print axioms SeedProofs.Hash.keccak_rho_pi_c_eq_fips
#print axioms SeedProofs.Hash.keccak_f1600_c_eq_fips
#print axioms SeedProofs.Hash.sha3_update_append
#print axioms SeedProofs.Hash.sha3_update_chunks
#print axioms SeedProofs.Hash.sha3_streaming_equiv
#print axioms SeedProofs.Hash.sha3_streaming_chunks_equiv
#print axioms SeedProofs.Hash.hv2_update_append
#print axioms SeedProofs.Hash.hv2_update_chunks
#print axioms SeedProofs.Hash.hv2_streaming_equiv_u64
#print axioms SeedProofs.Hash.hv2_streaming_chunks_equiv_u64
#print axioms SeedProofs.Hash.hv2_streaming_equiv
#print axioms SeedProofs.Hash.hv2_streaming_chunks_equiv
#print axioms SeedProofs.Hash.hv2_hash_eq_spec
#print axioms SeedProofs.Hash.hv2_spec_length
#print axioms SeedProofs.Hash.hv2_final_length
#print axioms SeedProofs.Hash.hv2_domain_separation_concat
#print axioms SeedProofs.Hash.hv2_domain_separation_split
#print axioms SeedProofs.Hash.hv2_tag_prefix_injective
#print axioms SeedProofs.Hash.hv2_collision_implies_dual_collision
#print axioms SeedProofs.Hash.hv2_cross_tag_collision_implies_dual_collision
#print axioms SeedProofs.Hash.sha512_nist_empty
#print axioms SeedProofs.Hash.sha512_nist_abc
#print axioms SeedProofs.Hash.sha512_nist_m896
#print axioms SeedProofs.Hash.sha512_c_nist_empty
#print axioms SeedProofs.Hash.sha512_c_nist_abc
#print axioms SeedProofs.Hash.sha512_c_nist_m896
#print axioms SeedProofs.Hash.sha3_512_nist_empty
#print axioms SeedProofs.Hash.sha3_512_nist_abc
#print axioms SeedProofs.Hash.sha3_512_boundary_71b
#print axioms SeedProofs.Hash.sha3_512_boundary_72b
#print axioms SeedProofs.Hash.sha3_512_nist_m896
#print axioms SeedProofs.Hash.sha3_512_c_nist_empty
#print axioms SeedProofs.Hash.sha3_512_c_nist_abc
#print axioms SeedProofs.Hash.sha3_512_c_boundary_71b
#print axioms SeedProofs.Hash.sha3_512_c_boundary_72b
#print axioms SeedProofs.Hash.sha3_512_c_nist_m896
#print axioms SeedProofs.Hash.hv2_vector_TAG_abc
#print axioms SeedProofs.Hash.KECCAK_PI_matches_formula
#print axioms SeedProofs.Hash.sha512_spec_length
#print axioms SeedProofs.Hash.sha3_512_spec_length
#print axioms SeedProofs.Hash.xor_8bytes_eq_rd_le64
#print axioms SeedProofs.Hash.xor_0x06_0x80_eq_0x86
#print axioms SeedProofs.Hash.sha512_bitlen_hi_eq
#print axioms SeedProofs.Hash.sha512_bitlen_lo_eq
