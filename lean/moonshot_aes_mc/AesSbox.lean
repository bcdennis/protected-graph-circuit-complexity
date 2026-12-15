import MultiXag

/-!
# NIST FIPS-197 AES S-Box (8 ≤ MC ≤ 32) and PRESENT S-Box (MC = 4)

Pure Lean 4 (`Init` only, zero Mathlib, pure kernel `rfl`) machine-checked proofs:
1. Exact NIST FIPS-197 algebraic AES S-Box (`x ↦ A * x^{-1} ⊕ 0x63` in
   `GF(2^8) = F_2[α] / (α^8 + α^4 + α^3 + α + 1)` with `0^{-1} = 0`), proved identical
   to the explicit 256-byte NIST FIPS-197 Table 4 lookup table (`aesSbox_eq_fips197_table`).
2. Boyar–Peralta (2010) tower-field 32-AND XAG circuit for the AES S-Box
   (`GF((2^4)^2)` with 3 × 9 = 27 ANDs for `GF(2^4)` Karatsuba multiplications and
   5 ANDs for `GF(2^4)` inversion = 32 ANDs), certified by pure kernel `rfl`
   (`aes_bp32_matches_fips197`, `aes_mc_le_32`).
3. Nonlinear output-span lower bound `aes_mc_ge_8 : McLB aesSboxFn 8` certified across all
   255 non-empty output masks via pure kernel `rfl` second-derivative witnesses, yielding
   `aes_mc_bounds : McLB aesSboxFn 8 ∧ McUB aesSboxFn 32`.
4. Exact multiplicative complexity `present_mc_eq_4 : McEq presentSboxFn 4` for the 4-bit
   PRESENT S-Box via an explicit 4-AND XAG circuit (`present_mc_le_4`) and nonlinear
   output-span lower bound across all 15 non-empty output masks (`present_mc_ge_4`).
5. Wrong-circuit rejection self-tests (`wrong_aes_circuit_rejected`,
   `wrong_present_circuit_rejected`) certified by pure kernel `rfl`.
-/

namespace MoonshotAesMc

/-! ## Section 1: Exact Algebraic NIST FIPS-197 AES S-Box vs Lookup Table -/

/-- Multiplication by `α` (`xtime`) in `GF(2^8) = F_2[α] / (α^8 + α^4 + α^3 + α + 1)`. -/
def gf256Xtime (a : Nat) : Nat :=
  let s := (a <<< 1) &&& 0xFF
  if (a &&& 0x80) != 0 then s ^^^ 0x1B else s

/-- One step of Russian-peasant multiplication in `GF(2^8)`. -/
def gf256MulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    let acc' := if (b &&& 1) != 0 then acc ^^^ a else acc
    gf256MulAux k (gf256Xtime a) (b >>> 1) acc'

/-- Exact multiplication in `GF(2^8) = F_2[α] / (α^8 + α^4 + α^3 + α + 1)`. -/
def gf256Mul (a b : Nat) : Nat :=
  gf256MulAux 8 (a &&& 0xFF) (b &&& 0xFF) 0

/-- Exact multiplicative inverse in `GF(2^8)` with `0^{-1} = 0`, computed via the
    11-multiplication addition chain for `a ↦ a^254`. -/
def gf256Inv (a : Nat) : Nat :=
  let a2   := gf256Mul a a
  let a3   := gf256Mul a2 a
  let a6   := gf256Mul a3 a3
  let a12  := gf256Mul a6 a6
  let a14  := gf256Mul a12 a2
  let a15  := gf256Mul a14 a
  let a30  := gf256Mul a15 a15
  let a60  := gf256Mul a30 a30
  let a120 := gf256Mul a60 a60
  let a240 := gf256Mul a120 a120
  gf256Mul a240 a14

/-- Exact NIST FIPS-197 Eq. (5.1) affine transformation over `F_2^8`:
    `s_i = b_i ⊕ b_{(i+4) mod 8} ⊕ b_{(i+5) mod 8} ⊕ b_{(i+6) mod 8} ⊕ b_{(i+7) mod 8} ⊕ c_i`,
    with `c = 0x63`. -/
def aesAffineBit (b i : Nat) : Bool :=
  b.testBit i ^^
  b.testBit ((i + 4) % 8) ^^
  b.testBit ((i + 5) % 8) ^^
  b.testBit ((i + 6) % 8) ^^
  b.testBit ((i + 7) % 8) ^^
  (0x63 : Nat).testBit i

def aesAffine (b : Nat) : Nat :=
  packBits 8 (aesAffineBit b)

/-- Algebraic NIST FIPS-197 AES S-Box: `x ↦ A * x^{-1} ⊕ 0x63`. -/
def aesSboxAlg (x : Nat) : Nat :=
  aesAffine (gf256Inv x)

/-- Verbatim 256-byte NIST FIPS-197 Table 4 AES S-Box lookup table. -/
def fips197TableList : List Nat :=
  [ 0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16 ]

/-- O(1) kernel-packed row representation of `fips197TableList` (16 × 128-bit rows). -/
def fips197Row : Nat → Nat
  |  0 => 0x76abd7fe2b670130c56f6bf27b777c63
  |  1 => 0xc072a49cafa2d4adf04759fa7dc982ca
  |  2 => 0x1531d871f1e5a534ccf73f362693fdb7
  |  3 => 0x75b227ebe28012079a059618c323c704
  |  4 => 0x842fe329b3d63b52a05a6e1b1a2c8309
  |  5 => 0xcf584c4a39becb6a5bb1fc20ed00d153
  |  6 => 0xa89f3c507f02f94585334d43fbaaefd0
  |  7 => 0xd2f3ff1021dab6bcf5389d928f40a351
  |  8 => 0x73195d643d7ea7c41744975fec130ccd
  |  9 => 0xdb0b5ede14b8ee4688902a22dc4f8160
  | 10 => 0x79e4959162acd3c25c2406490a3a32e0
  | 11 => 0x08ae7a65eaf4566ca94ed58d6d37c8e7
  | 12 => 0x8a8bbd4b1f74dde8c6b4a61c2e2578ba
  | 13 => 0x9e1dc186b95735610ef6034866b53e70
  | 14 => 0xdf2855cee9871e9b948ed9691198f8e1
  | 15 => 0x16bb54b00f2d99416842e6bf0d89a18c
  |  _ => 0

/-- Fast O(1) lookup function for the NIST FIPS-197 AES S-Box table. -/
def fips197Table (x : Nat) : Nat :=
  (fips197Row (x >>> 4) >>> ((x &&& 15) * 8)) &&& 0xFF

/-- Exact AES S-Box as a function `Fin 256 → Fin 256` (algebraic FIPS-197 definition). -/
def aesSbox (x : Fin 256) : Fin 256 :=
  ⟨aesSboxAlg x.val, packBits_lt 8 _⟩

/-- Exact AES S-Box as an 8-bit multi-output Boolean function `(Fin 8 → Bool) → (Fin 8 → Bool)`. -/
def aesSboxFn : (Fin 8 → Bool) → (Fin 8 → Bool) :=
  evalTableFn 8 8 aesSboxAlg

/-- Pure-kernel check: `gf256Inv` is the exact multiplicative inverse in `GF(2^8)` with `0⁻¹ = 0`. -/
theorem gf256_inv_check :
    checkRangePow2 (fun x => if x == 0 then gf256Inv x == 0 else gf256Mul x (gf256Inv x) == 1) 8 0 = true :=
  rfl

theorem gf256_inv_spec (x : Fin 256) :
    (x.val = 0 → gf256Inv x.val = 0) ∧ (x.val ≠ 0 → gf256Mul x.val (gf256Inv x.val) = 1) := by
  have h := checkRangePow2_spec gf256_inv_check x.val (Nat.zero_le _) (by simp)
  constructor
  · intro hz
    have hb : (x.val == 0) = true := beq_iff_eq.mpr hz
    simp only [hb, ite_true, beq_iff_eq] at h
    exact h
  · intro hnz
    have hb : (x.val == 0) = false := beq_false_of_ne hnz
    simp only [hb, Bool.false_eq_true, ite_false, beq_iff_eq] at h
    exact h

/-- Pure-kernel `rfl` check: algebraic FIPS-197 AES S-Box equals the O(1) packed table on all 256 bytes. -/
theorem aesSboxAlg_eq_fips197Table_check :
    checkRangePow2 (fun x => aesSboxAlg x == fips197Table x) 8 0 = true :=
  rfl

/-- Pure-kernel `rfl` check: O(1) packed table equals the verbatim 256-byte FIPS-197 list on all 256 bytes. -/
theorem fips197Table_eq_list_check :
    checkRangePow2 (fun x => fips197Table x == fips197TableList.getD x 0) 8 0 = true :=
  rfl

/-- The exact algebraic FIPS-197 AES S-Box equals the explicit 256-byte NIST FIPS-197 table
    on every input `x : Fin 256`. -/
theorem aesSbox_eq_fips197_table (x : Fin 256) :
    aesSboxAlg x.val = fips197TableList.getD x.val 0 := by
  have h1 := beq_iff_eq.mp (checkRangePow2_spec aesSboxAlg_eq_fips197Table_check x.val (Nat.zero_le _) (by simp))
  have h2 := beq_iff_eq.mp (checkRangePow2_spec fips197Table_eq_list_check x.val (Nat.zero_le _) (by simp))
  exact h1.trans h2

theorem aesSboxAlg_eq_fips197Table (x : Fin 256) :
    aesSboxAlg x.val = fips197Table x.val :=
  beq_iff_eq.mp (checkRangePow2_spec aesSboxAlg_eq_fips197Table_check x.val (Nat.zero_le _) (by simp))

theorem aesSboxFn_eq_fips197Fn : aesSboxFn = evalTableFn 8 8 fips197Table := by
  funext x
  unfold aesSboxFn evalTableFn
  have hx : packFin 8 x < 256 := packFin_lt 8 x
  rw [aesSboxAlg_eq_fips197Table ⟨packFin 8 x, hx⟩]

/-! ## Section 2: Boyar–Peralta (2010) 32-AND AES S-Box Circuit & `8 ≤ MC(AES) ≤ 32` -/

/-- Exact 32-AND tower-field Boyar–Peralta XAG circuit for the NIST FIPS-197 AES S-Box:
    - Gates `0..8`   (9 ANDs): first `GF(2^4)` Karatsuba multiplication `x_0 * (x_0 + x_1)`
    - Gates `9..13`  (5 ANDs): optimal 5-AND `GF(2^4)` inversion `d ↦ d^{-1}`
    - Gates `14..22` (9 ANDs): second `GF(2^4)` Karatsuba multiplication `x_1 * d^{-1}`
    - Gates `23..31` (9 ANDs): third `GF(2^4)` Karatsuba multiplication `(x_0 + x_1) * d^{-1}`
    - Outputs `0..7` (0 ANDs): tower-to-AES basis map composed with FIPS-197 affine transform. -/
def aesBp32Gates : List XagGate :=
  [ -- First GF(2^4) Karatsuba multiply (9 ANDs, wires 8..16)
    ⟨⟨0xa1, false⟩, ⟨0xd1, false⟩⟩,
    ⟨⟨0xe4, false⟩, ⟨0xe8, false⟩⟩,
    ⟨⟨0x45, false⟩, ⟨0x39, false⟩⟩,
    ⟨⟨0xe0, false⟩, ⟨0x3e, false⟩⟩,
    ⟨⟨0x18, false⟩, ⟨0xb8, false⟩⟩,
    ⟨⟨0xf8, false⟩, ⟨0x86, false⟩⟩,
    ⟨⟨0x41, false⟩, ⟨0xef, false⟩⟩,
    ⟨⟨0xfc, false⟩, ⟨0x50, false⟩⟩,
    ⟨⟨0xbd, false⟩, ⟨0xbf, false⟩⟩,
    -- Optimal 5-AND GF(2^4) inversion (5 ANDs, wires 17..21)
    ⟨⟨0x2bac, false⟩, ⟨0xf6de, false⟩⟩,
    ⟨⟨0x1ada0, false⟩, ⟨0x3980e, false⟩⟩,
    ⟨⟨0x15b7e, false⟩, ⟨0x6f6de, false⟩⟩,
    ⟨⟨0x1b3a2, false⟩, ⟨0x8f6de, false⟩⟩,
    ⟨⟨0x1e02, false⟩, ⟨0x35b7e, false⟩⟩,
    -- Second GF(2^4) Karatsuba multiply (9 ANDs, wires 22..30)
    ⟨⟨0x70, false⟩, ⟨0x29980e, false⟩⟩,
    ⟨⟨0xc, false⟩, ⟨0x3b70d2, false⟩⟩,
    ⟨⟨0x7c, false⟩, ⟨0x12e8dc, false⟩⟩,
    ⟨⟨0xde, false⟩, ⟨0x1fb3a2, false⟩⟩,
    ⟨⟨0xa0, false⟩, ⟨0x2d6ed0, false⟩⟩,
    ⟨⟨0x7e, false⟩, ⟨0x32dd72, false⟩⟩,
    ⟨⟨0xae, false⟩, ⟨0x362bac, false⟩⟩,
    ⟨⟨0xac, false⟩, ⟨0x161e02, false⟩⟩,
    ⟨⟨0x2, false⟩, ⟨0x2035ae, false⟩⟩,
    -- Third GF(2^4) Karatsuba multiply (9 ANDs, wires 31..39)
    ⟨⟨0xd1, false⟩, ⟨0x29980e, false⟩⟩,
    ⟨⟨0xe8, false⟩, ⟨0x3b70d2, false⟩⟩,
    ⟨⟨0x39, false⟩, ⟨0x12e8dc, false⟩⟩,
    ⟨⟨0x3e, false⟩, ⟨0x1fb3a2, false⟩⟩,
    ⟨⟨0xb8, false⟩, ⟨0x2d6ed0, false⟩⟩,
    ⟨⟨0x86, false⟩, ⟨0x32dd72, false⟩⟩,
    ⟨⟨0xef, false⟩, ⟨0x362bac, false⟩⟩,
    ⟨⟨0x50, false⟩, ⟨0x161e02, false⟩⟩,
    ⟨⟨0xbf, false⟩, ⟨0x2035ae, false⟩⟩ ]

def aesBp32Outputs : Fin 8 → AffForm
  | ⟨0, _⟩ => ⟨0xaddc000000, true⟩
  | ⟨1, _⟩ => ⟨0x7437400000, true⟩
  | ⟨2, _⟩ => ⟨0xb761800000, false⟩
  | ⟨3, _⟩ => ⟨0xadbd800000, false⟩
  | ⟨4, _⟩ => ⟨0xcc37400000, false⟩
  | ⟨5, _⟩ => ⟨0x61b0c00000, true⟩
  | ⟨6, _⟩ => ⟨0x07800000, true⟩
  | ⟨7, _⟩ => ⟨0xc300000000, false⟩

/-- Boyar–Peralta 32-AND multi-output XAG circuit for the NIST FIPS-197 AES S-Box. -/
def aesBp32Circuit : MultiXagCircuit 8 8 where
  gates := aesBp32Gates
  outputs := aesBp32Outputs

theorem aesBp32Circuit_andCount : aesBp32Circuit.andCount = 32 := rfl

/-- Pure kernel `rfl` certification: the 32-AND Boyar–Peralta circuit matches NIST FIPS-197
    on all 256 8-bit inputs. -/
theorem aes_bp32_matches_fips197 :
    checkMultiXagEq 6 aesBp32Circuit fips197Table = true :=
  rfl

/-- **Headline Upper Bound:** `MC(AES S-Box) ≤ 32` via Boyar–Peralta's 32-AND XAG circuit. -/
theorem aes_mc_le_32 : McUB aesSboxFn 32 := by
  rw [aesSboxFn_eq_fips197Fn]
  exact mcUB_of_checkMultiXagEq aesBp32Circuit fips197Table (by decide) (by decide)
    aes_bp32_matches_fips197

/-- Pure kernel `rfl` certification: all 255 non-empty output masks of the AES S-Box have a
    nonzero second derivative at `(x = 0, a = 1, b ≤ 18)`, so none is affine. -/
theorem aes_nonlin_indep_check :
    checkNonlinIndep 8 3 1 18 fips197Table = true :=
  rfl

/-- **Headline Lower Bound:** `MC(AES S-Box) ≥ 8` via nonlinear output-span dimension. -/
theorem aes_mc_ge_8 : McLB aesSboxFn 8 := by
  rw [aesSboxFn_eq_fips197Fn]
  exact mcLB_of_checkNonlinIndep fips197Table (by decide) (by decide) (by decide)
    aes_nonlin_indep_check

/-- **Combined AES S-Box Multiplicative Complexity Bounds:** `8 ≤ MC(AES) ≤ 32`. -/
theorem aes_mc_bounds : McLB aesSboxFn 8 ∧ McUB aesSboxFn 32 :=
  ⟨aes_mc_ge_8, aes_mc_le_32⟩

/-! ## Section 2B: Symplectic 29-AND AES S-Box (`MC(AES) ≤ 29`) & 30-AND Depth-4 (`MC_depth4 ≤ 30`) -/

/-- Exact 29-AND symplectic-Stage-3 XAG circuit for the NIST FIPS-197 AES S-Box
    (9 Stage-1 + 5 Stage-2 + 15 symplectic mod-Stage-1 Stage-3 = 29 ANDs, mult depth 5). -/
def aes29Gates : List XagGate :=
  [ ⟨⟨0x63, false⟩, ⟨0x61, false⟩⟩,
    ⟨⟨0xe1, false⟩, ⟨0x4f, false⟩⟩,
    ⟨⟨0x82, false⟩, ⟨0x2e, false⟩⟩,
    ⟨⟨0xe7, false⟩, ⟨0x9b, false⟩⟩,
    ⟨⟨0x71, false⟩, ⟨0x1, false⟩⟩,
    ⟨⟨0x96, false⟩, ⟨0x9a, false⟩⟩,
    ⟨⟨0x84, false⟩, ⟨0xfa, false⟩⟩,
    ⟨⟨0x90, false⟩, ⟨0x4e, false⟩⟩,
    ⟨⟨0x14, false⟩, ⟨0xb4, false⟩⟩,
    ⟨⟨0x185ac, false⟩, ⟨0x1a8de, false⟩⟩,
    ⟨⟨0x2c6ae, false⟩, ⟨0x158a0, false⟩⟩,
    ⟨⟨0x14302, false⟩, ⟨0x2f07e, false⟩⟩,
    ⟨⟨0xc6ae, false⟩, ⟨0xa0000, false⟩⟩,
    ⟨⟨0xf07e, false⟩, ⟨0x60000, false⟩⟩,
    ⟨⟨0x25588c, false⟩, ⟨0x4f07e, false⟩⟩,
    ⟨⟨0xc363e, false⟩, ⟨0x3c1ba2, false⟩⟩,
    ⟨⟨0x4f09f, false⟩, ⟨0x21a891, false⟩⟩,
    ⟨⟨0x302d72, false⟩, ⟨0xc36f4, false⟩⟩,
    ⟨⟨0xc362a, false⟩, ⟨0x3c1b26, false⟩⟩,
    ⟨⟨0x8c6ae, false⟩, ⟨0x1943e9, false⟩⟩,
    ⟨⟨0xc36d0, false⟩, ⟨0x3c1b68, false⟩⟩,
    ⟨⟨0x302d3c, false⟩, ⟨0xc3640, false⟩⟩,
    ⟨⟨0x4f0b1, false⟩, ⟨0x21a8de, false⟩⟩,
    ⟨⟨0x2558c3, false⟩, ⟨0x4f01f, false⟩⟩,
    ⟨⟨0x194373, false⟩, ⟨0x8c6af, false⟩⟩,
    ⟨⟨0x19430f, false⟩, ⟨0x1185ac, false⟩⟩,
    ⟨⟨0x8c648, false⟩, ⟨0x194302, false⟩⟩,
    ⟨⟨0x11854b, false⟩, ⟨0x194399, false⟩⟩,
    ⟨⟨0x2558a0, false⟩, ⟨0x4f09d, false⟩⟩ ]

def aes29Outputs : Fin 8 → AffForm
  | ⟨0, _⟩ => ⟨0xc44ddfb7c, true⟩
  | ⟨1, _⟩ => ⟨0xb384737e, true⟩
  | ⟨2, _⟩ => ⟨0x1973d9d902, false⟩
  | ⟨3, _⟩ => ⟨0x78cd91202, false⟩
  | ⟨4, _⟩ => ⟨0xbcdc05b00, false⟩
  | ⟨5, _⟩ => ⟨0x1ca095fcd2, true⟩
  | ⟨6, _⟩ => ⟨0xb2e80d800, true⟩
  | ⟨7, _⟩ => ⟨0xae7c0cb00, false⟩

/-- 29-AND multi-output XAG circuit for the NIST FIPS-197 AES S-Box. -/
def aes29Circuit : MultiXagCircuit 8 8 where
  gates := aes29Gates
  outputs := aes29Outputs

theorem aes29Circuit_andCount : aes29Circuit.andCount = 29 := rfl

/-- Pure kernel `rfl` certification: `aes29Circuit` matches NIST FIPS-197 on all 256 inputs. -/
theorem aes_29and_matches_fips197 :
    checkMultiXagEq 6 aes29Circuit fips197Table = true :=
  rfl

/-- **Headline Improved Upper Bound:** `MC(AES S-Box) ≤ 29` (3 ANDs below Boyar–Peralta 32). -/
theorem aes_mc_le_29 : McUB aesSboxFn 29 := by
  rw [aesSboxFn_eq_fips197Fn]
  exact mcUB_of_checkMultiXagEq aes29Circuit fips197Table (by decide) (by decide)
    aes_29and_matches_fips197

/-- **Tightened AES S-Box Multiplicative Complexity Bounds:** `8 ≤ MC(AES) ≤ 29`. -/
theorem aes_mc_bounds_29 : McLB aesSboxFn 8 ∧ McUB aesSboxFn 29 :=
  ⟨aes_mc_ge_8, aes_mc_le_29⟩

/-- Exact 30-AND multiplicative-depth-4 XAG circuit for the NIST FIPS-197 AES S-Box
    (9 Stage-1 + 6 depth-2 Stage-2 + 15 symplectic Stage-3 = 30 ANDs, layers [9,2,4,15]). -/
def aes30d4Gates : List XagGate :=
  [ ⟨⟨0x63, false⟩, ⟨0x61, false⟩⟩,
    ⟨⟨0xe1, false⟩, ⟨0x4f, false⟩⟩,
    ⟨⟨0x82, false⟩, ⟨0x2e, false⟩⟩,
    ⟨⟨0xe7, false⟩, ⟨0x9b, false⟩⟩,
    ⟨⟨0x71, false⟩, ⟨0x1, false⟩⟩,
    ⟨⟨0x96, false⟩, ⟨0x9a, false⟩⟩,
    ⟨⟨0x84, false⟩, ⟨0xfa, false⟩⟩,
    ⟨⟨0x90, false⟩, ⟨0x4e, false⟩⟩,
    ⟨⟨0x14, false⟩, ⟨0xb4, false⟩⟩,
    ⟨⟨0x185ac, false⟩, ⟨0x1a8de, false⟩⟩,
    ⟨⟨0xc6ae, false⟩, ⟨0xf07e, false⟩⟩,
    ⟨⟨0x2c6ae, false⟩, ⟨0x158a0, false⟩⟩,
    ⟨⟨0x54302, false⟩, ⟨0x1a8de, false⟩⟩,
    ⟨⟨0x2f07e, false⟩, ⟨0x14302, false⟩⟩,
    ⟨⟨0x558a0, false⟩, ⟨0x185ac, false⟩⟩,
    ⟨⟨0x11588c, false⟩, ⟨0x8f07e, false⟩⟩,
    ⟨⟨0x28363e, false⟩, ⟨0x501ba2, false⟩⟩,
    ⟨⟨0x8f09f, false⟩, ⟨0x19a891, false⟩⟩,
    ⟨⟨0x782d72, false⟩, ⟨0x2836f4, false⟩⟩,
    ⟨⟨0x28362a, false⟩, ⟨0x501b26, false⟩⟩,
    ⟨⟨0x20c6ae, false⟩, ⟨0x4143e9, false⟩⟩,
    ⟨⟨0x2836d0, false⟩, ⟨0x501b68, false⟩⟩,
    ⟨⟨0x782d3c, false⟩, ⟨0x283640, false⟩⟩,
    ⟨⟨0x8f0b1, false⟩, ⟨0x19a8de, false⟩⟩,
    ⟨⟨0x1158c3, false⟩, ⟨0x8f01f, false⟩⟩,
    ⟨⟨0x414373, false⟩, ⟨0x20c6af, false⟩⟩,
    ⟨⟨0x41430f, false⟩, ⟨0x6185ac, false⟩⟩,
    ⟨⟨0x20c648, false⟩, ⟨0x414302, false⟩⟩,
    ⟨⟨0x61854b, false⟩, ⟨0x414399, false⟩⟩,
    ⟨⟨0x1158a0, false⟩, ⟨0x8f09d, false⟩⟩ ]

def aes30d4Outputs : Fin 8 → AffForm
  | ⟨0, _⟩ => ⟨0x1889c9fb7c, true⟩
  | ⟨1, _⟩ => ⟨0x16708737e, true⟩
  | ⟨2, _⟩ => ⟨0x32e7c1d902, false⟩
  | ⟨3, _⟩ => ⟨0xf19c11202, false⟩
  | ⟨4, _⟩ => ⟨0x179b805b00, false⟩
  | ⟨5, _⟩ => ⟨0x394169fcd2, true⟩
  | ⟨6, _⟩ => ⟨0x165d00d800, true⟩
  | ⟨7, _⟩ => ⟨0x15cf80cb00, false⟩

/-- 30-AND multiplicative-depth-4 multi-output XAG circuit for the NIST FIPS-197 AES S-Box. -/
def aes30d4Circuit : MultiXagCircuit 8 8 where
  gates := aes30d4Gates
  outputs := aes30d4Outputs

theorem aes30d4Circuit_andCount : aes30d4Circuit.andCount = 30 := rfl

/-- Pure kernel `rfl` certification: `aes30d4Circuit` matches NIST FIPS-197 on all 256 inputs. -/
theorem aes_30and_depth4_matches_fips197 :
    checkMultiXagEq 6 aes30d4Circuit fips197Table = true :=
  rfl

/-- **Headline Depth-4 Upper Bound:** `MC(AES S-Box) ≤ 30` achieved at multiplicative depth 4. -/
theorem aes_mc_le_30_depth4 : McUB aesSboxFn 30 := by
  rw [aesSboxFn_eq_fips197Fn]
  exact mcUB_of_checkMultiXagEq aes30d4Circuit fips197Table (by decide) (by decide)
    aes_30and_depth4_matches_fips197

/-- Exact O(1)-bitwise multiplicative-depth layer checker (`checkMultDepthLe n maxD gates`):
    maintains cumulative bitmasks `layers` where `layers[k]` has bit `i` set iff wire `i`
    has multiplicative depth `≤ k`. A gate has depth `≤ k` iff both input masks are subsets
    of `layers[k - 1]`. -/
def minLayerFor (m1 m2 : Nat) : Nat → List Nat → Option Nat
  | _, [] => none
  | k, lmask :: rest =>
    if (m1 &&& lmask == m1) && (m2 &&& lmask == m2) then some k
    else minLayerFor m1 m2 (k + 1) rest

def setBitFrom (bit : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | 0, lmask :: rest => (lmask ||| bit) :: setBitFrom bit 0 rest
  | k + 1, lmask :: rest => lmask :: setBitFrom bit k rest

def checkMultDepthAux (idx : Nat) (layers : List Nat) : List XagGate → Bool
  | [] => true
  | g :: gs =>
    match minLayerFor g.left.mask g.right.mask 0 layers with
    | none => false
    | some k =>
      if k + 1 < layers.length then
        checkMultDepthAux (idx + 1) (setBitFrom (1 <<< idx) (k + 1) layers) gs
      else false

def checkMultDepthLe {n m : Nat} (maxD : Nat) (C : MultiXagCircuit n m) : Bool :=
  let initMask := (1 <<< n) - 1
  checkMultDepthAux n (List.replicate (maxD + 1) initMask) C.gates

/-- Pure kernel `rfl`: `aes29Circuit` has multiplicative depth `≤ 5` (and `> 4`, i.e. exact 5),
    and `aes30d4Circuit` has multiplicative depth `≤ 4` (and `> 3`, i.e. exact 4). -/
theorem aes29_multDepth_le_5 : checkMultDepthLe 5 aes29Circuit = true := rfl
theorem aes29_multDepth_not_le_4 : checkMultDepthLe 4 aes29Circuit = false := rfl
theorem aes30d4_multDepth_le_4 : checkMultDepthLe 4 aes30d4Circuit = true := rfl
theorem aes30d4_multDepth_not_le_3 : checkMultDepthLe 3 aes30d4Circuit = false := rfl

/-! ## Section 3: PRESENT 4-Bit S-Box Exact `MC(PRESENT) = 4` -/

/-- Exact 4-bit PRESENT S-Box lookup table (Bogdanov et al., CHES 2007). -/
def presentSboxList : List Nat :=
  [0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD, 0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2]

/-- O(1) packed 64-bit lookup for the PRESENT 4-bit S-Box. -/
def presentSboxTable (x : Nat) : Nat :=
  (0x21748fe3da09b65c >>> ((x &&& 15) * 4)) &&& 0xF

theorem presentSboxTable_eq_list_check :
    checkRangePow2 (fun x => presentSboxTable x == presentSboxList.getD x 0) 4 0 = true :=
  rfl

theorem presentSboxTable_eq_list (x : Fin 16) :
    presentSboxTable x.val = presentSboxList.getD x.val 0 :=
  beq_iff_eq.mp (checkRangePow2_spec presentSboxTable_eq_list_check x.val (Nat.zero_le _) (by simp))

/-- PRESENT S-Box as `Fin 16 → Fin 16`. -/
def presentSbox (x : Fin 16) : Fin 16 :=
  ⟨presentSboxTable x.val, by
    unfold presentSboxTable
    have h := Nat.and_le_right (n := 0x21748fe3da09b65c >>> ((x.val &&& 15) * 4)) (m := 0xF)
    omega⟩

/-- PRESENT S-Box as a 4-bit multi-output Boolean function `(Fin 4 → Bool) → (Fin 4 → Bool)`. -/
def presentSboxFn : (Fin 4 → Bool) → (Fin 4 → Bool) :=
  evalTableFn 4 4 presentSboxTable

/-- Exact 4-AND XAG circuit for the PRESENT 4-bit S-Box:
    - `g0 = x1 ∧ x2`
    - `g1 = x3 ∧ (x1 ⊕ x2)`
    - `g2 = x0 ∧ (g0 ⊕ g1)`
    - `g3 = (x0 ⊕ x3) ∧ (g1 ⊕ x1 ⊕ x3)`
    - `y0 = x0 ⊕ x2 ⊕ x3 ⊕ g0`
    - `y1 = x1 ⊕ x3 ⊕ g1 ⊕ g2`
    - `y2 = 1 ⊕ x2 ⊕ g1 ⊕ g3`
    - `y3 = 1 ⊕ x0 ⊕ x1 ⊕ x3 ⊕ g0 ⊕ g2`. -/
def present4Gates : List XagGate :=
  [ ⟨⟨0x02, false⟩, ⟨0x04, false⟩⟩,
    ⟨⟨0x08, false⟩, ⟨0x06, false⟩⟩,
    ⟨⟨0x01, false⟩, ⟨0x30, false⟩⟩,
    ⟨⟨0x09, false⟩, ⟨0x2a, false⟩⟩ ]

def present4Outputs : Fin 4 → AffForm
  | ⟨0, _⟩ => ⟨0x1d, false⟩
  | ⟨1, _⟩ => ⟨0x6a, false⟩
  | ⟨2, _⟩ => ⟨0xa4, true⟩
  | ⟨3, _⟩ => ⟨0x5b, true⟩

def present4Circuit : MultiXagCircuit 4 4 where
  gates := present4Gates
  outputs := present4Outputs

theorem present4Circuit_andCount : present4Circuit.andCount = 4 := rfl

/-- Pure kernel `rfl` certification: `present4Circuit` matches the PRESENT S-Box on all 16 inputs. -/
theorem present_4and_matches :
    checkMultiXagEq 3 present4Circuit presentSboxTable = true :=
  rfl

/-- Upper bound: `MC(PRESENT) ≤ 4`. -/
theorem present_mc_le_4 : McUB presentSboxFn 4 :=
  mcUB_of_checkMultiXagEq present4Circuit presentSboxTable (by decide) (by decide)
    present_4and_matches

/-- Pure kernel `rfl` certification: all 15 non-empty output masks of PRESENT have a nonzero
    second derivative at `(x = 0, a ≤ 2, b ≤ 8)`. -/
theorem present_nonlin_indep_check :
    checkNonlinIndep 4 2 2 8 presentSboxTable = true :=
  rfl

/-- Lower bound: `MC(PRESENT) ≥ 4` via nonlinear output-span dimension. -/
theorem present_mc_ge_4 : McLB presentSboxFn 4 :=
  mcLB_of_checkNonlinIndep presentSboxTable (by decide) (by decide) (by decide)
    present_nonlin_indep_check

/-- **Headline Exact Theorem:** `MC(PRESENT) = 4`. -/
theorem present_mc_eq_4 : McEq presentSboxFn 4 :=
  ⟨present_mc_le_4, present_mc_ge_4⟩

/-! ## Section 4: Wrong-Circuit Rejection Self-Tests (`rfl`) -/

/-- Corrupted AES circuit: flips the bias bit on output 0 of `aesBp32Circuit`. -/
def aesBp32Wrong : MultiXagCircuit 8 8 where
  gates := aesBp32Gates
  outputs := fun j =>
    match j with
    | ⟨0, _⟩ => ⟨0xaddc000000, false⟩
    | _ => aesBp32Outputs j

/-- Corrupted PRESENT circuit: flips the bias bit on output 0 of `present4Circuit`. -/
def presentWrong : MultiXagCircuit 4 4 where
  gates := present4Gates
  outputs := fun j =>
    match j with
    | ⟨0, _⟩ => ⟨0x1d, true⟩
    | _ => present4Outputs j

/-- Pure kernel `rfl` self-test: a 1-bit corruption in the 32-AND AES circuit is rejected. -/
theorem wrong_aes_circuit_rejected :
    checkMultiXagEq 6 aesBp32Wrong fips197Table = false :=
  rfl

/-- Pure kernel `rfl` self-test: a 1-bit corruption in the 4-AND PRESENT circuit is rejected. -/
theorem wrong_present_circuit_rejected :
    checkMultiXagEq 3 presentWrong presentSboxTable = false :=
  rfl

end MoonshotAesMc
