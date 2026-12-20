import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kummer Surface Algebraic Formulas and Degree-8 Nullstellensatz Certificates

This module defines the homogeneous Kummer quartic KHom, duplication quartics delta,
2-torsion translation M_T, biquadratic forms B_P2, and the four exact degree-8
Nullstellensatz certificates over ℤ certifying that delta is base-point-free on KHom = 0.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

/-- Explicit 4-tuple constructor on Fin 4. -/
def vec4 {α : Type*} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

@[simp] lemma vec4_0 {α : Type*} (a b c d : α) : vec4 a b c d 0 = a := rfl
@[simp] lemma vec4_1 {α : Type*} (a b c d : α) : vec4 a b c d 1 = b := rfl
@[simp] lemma vec4_2 {α : Type*} (a b c d : α) : vec4 a b c d 2 = c := rfl
@[simp] lemma vec4_3 {α : Type*} (a b c d : α) : vec4 a b c d 3 = d := rfl

/-- Homogeneous quartic defining the Kummer surface of FCurve over ℚ. -/
def KHom (k : Fin 4 → ℚ) : ℚ :=
  256 * k 0 ^ 4 - 1536 * k 0 ^ 3 * k 2 + 1024 * k 0 ^ 2 * k 1 * k 2
    + 32 * k 0 ^ 2 * k 1 * k 3 - 800 * k 0 ^ 2 * k 2 ^ 2 - 192 * k 0 ^ 2 * k 2 * k 3
    + 64 * k 0 * k 1 ^ 2 * k 2 - 192 * k 0 * k 1 * k 2 ^ 2 + 96 * k 0 * k 1 * k 2 * k 3
    + 96 * k 0 * k 2 ^ 3 - 64 * k 0 * k 2 ^ 2 * k 3 - 4 * k 0 * k 2 * k 3 ^ 2
    + k 1 ^ 2 * k 3 ^ 2 - 2 * k 1 * k 2 ^ 2 * k 3 + k 2 ^ 4

/-- Integer version of the homogeneous Kummer quartic KHom. -/
def KHomZ (a b c d : ℤ) : ℤ :=
  256 * a ^ 4 - 1536 * a ^ 3 * c + 1024 * a ^ 2 * b * c
    + 32 * a ^ 2 * b * d - 800 * a ^ 2 * c ^ 2 - 192 * a ^ 2 * c * d
    + 64 * a * b ^ 2 * c - 192 * a * b * c ^ 2 + 96 * a * b * c * d
    + 96 * a * c ^ 3 - 64 * a * c ^ 2 * d - 4 * a * c * d ^ 2
    + b ^ 2 * d ^ 2 - 2 * b * c ^ 2 * d + c ^ 4

lemma KHom_scale (lam : ℚ) (k : Fin 4 → ℚ) :
    KHom (fun i => lam * k i) = lam ^ 4 * KHom k := by
  unfold KHom
  ring

lemma KHom_intCast (v : Fin 4 → ℤ) :
    KHom (fun i => (v i : ℚ)) = (KHomZ (v 0) (v 1) (v 2) (v 3) : ℚ) := by
  unfold KHom KHomZ
  push_cast
  ring

/-- Exact integer Kummer duplication quartics deltaZ j v (j = 0, 1, 2, 3). -/
def deltaZ (j : Fin 4) (v : Fin 4 → ℤ) : ℤ :=
  let a := v 0; let b := v 1; let c := v 2; let d := v 3
  match j with
  | 0 =>
    2048 * a ^ 3 * b + 98304 * a ^ 3 * c + 3072 * a ^ 3 * d
      - 68608 * a ^ 2 * b * c - 2048 * a ^ 2 * b * d + 53248 * a ^ 2 * c ^ 2
      + 12416 * a ^ 2 * c * d + 192 * a ^ 2 * d ^ 2 - 4096 * a * b ^ 2 * c
      + 64 * a * b ^ 2 * d + 12416 * a * b * c ^ 2 - 6528 * a * b * c * d
      - 6144 * a * c ^ 3 + 4288 * a * c ^ 2 * d + 256 * a * c * d ^ 2
      + 4 * a * d ^ 3 - 64 * b ^ 3 * c + 192 * b ^ 2 * c ^ 2
      - 64 * b ^ 2 * d ^ 2 - 192 * b * c ^ 3 + 128 * b * c ^ 2 * d
      - 4 * b * c * d ^ 2 + 8 * c ^ 3 * d
  | 1 =>
    151552 * a ^ 3 * c + 1024 * a ^ 2 * b ^ 2 - 110592 * a ^ 2 * b * c
      + 3072 * a ^ 2 * b * d + 106496 * a ^ 2 * c ^ 2 + 14336 * a ^ 2 * c * d
      - 64 * a ^ 2 * d ^ 2 - 3072 * a * b ^ 2 * c - 2048 * a * b ^ 2 * d
      + 14336 * a * b * c ^ 2 - 6400 * a * b * c * d + 384 * a * b * d ^ 2
      - 9472 * a * c ^ 3 + 6912 * a * c ^ 2 * d + 192 * a * c * d ^ 2
      - 64 * b ^ 3 * d - 64 * b ^ 2 * c ^ 2 + 384 * b ^ 2 * c * d
      - 192 * b ^ 2 * d ^ 2 - 192 * b * c ^ 2 * d + 128 * b * c * d ^ 2
      + 4 * b * d ^ 3 + 4 * c ^ 2 * d ^ 2
  | 2 =>
    -(49152 * a ^ 3 * b) + 294912 * a ^ 3 * c + 2048 * a ^ 3 * d
      + 16384 * a ^ 2 * b ^ 2 - 198656 * a ^ 2 * b * c - 6144 * a ^ 2 * b * d
      + 159744 * a ^ 2 * c ^ 2 + 33792 * a ^ 2 * c * d + 1024 * a * b ^ 3
      - 12288 * a * b ^ 2 * c + 33792 * a * b * c ^ 2 - 16384 * a * b * c * d
      + 64 * a * b * d ^ 2 - 18432 * a * c ^ 3 + 12416 * a * c ^ 2 * d
      + 768 * a * c * d ^ 2 + 64 * b ^ 2 * c * d - 192 * b ^ 2 * d ^ 2
      - 128 * b * c ^ 3 + 384 * b * c ^ 2 * d - 192 * c ^ 3 * d
      + 64 * c ^ 2 * d ^ 2 + 4 * c * d ^ 3
  | 3 =>
    -(98304 * a ^ 3 * b) - 1081344 * a ^ 3 * c - 32768 * a ^ 3 * d
      + 24576 * a ^ 2 * b ^ 2 + 753664 * a ^ 2 * b * c + 20480 * a ^ 2 * b * d
      - 585728 * a ^ 2 * c ^ 2 - 141312 * a ^ 2 * c * d - 1536 * a ^ 2 * d ^ 2
      + 47104 * a * b ^ 2 * c - 141312 * a * b * c ^ 2 + 73728 * a * b * c * d
      + 67584 * a * c ^ 3 - 47104 * a * c ^ 2 * d - 2944 * a * c * d ^ 2
      + 256 * b ^ 4 - 1536 * b ^ 2 * c ^ 2 + 736 * b ^ 2 * d ^ 2
      + 2048 * b * c ^ 3 - 1280 * b * c ^ 2 * d - 384 * c ^ 3 * d
      + 96 * c ^ 2 * d ^ 2 + d ^ 4

/-- Rational Kummer duplication quartics delta j k (j = 0, 1, 2, 3). -/
def delta (j : Fin 4) (k : Fin 4 → ℚ) : ℚ :=
  let a := k 0; let b := k 1; let c := k 2; let d := k 3
  match j with
  | 0 =>
    2048 * a ^ 3 * b + 98304 * a ^ 3 * c + 3072 * a ^ 3 * d
      - 68608 * a ^ 2 * b * c - 2048 * a ^ 2 * b * d + 53248 * a ^ 2 * c ^ 2
      + 12416 * a ^ 2 * c * d + 192 * a ^ 2 * d ^ 2 - 4096 * a * b ^ 2 * c
      + 64 * a * b ^ 2 * d + 12416 * a * b * c ^ 2 - 6528 * a * b * c * d
      - 6144 * a * c ^ 3 + 4288 * a * c ^ 2 * d + 256 * a * c * d ^ 2
      + 4 * a * d ^ 3 - 64 * b ^ 3 * c + 192 * b ^ 2 * c ^ 2
      - 64 * b ^ 2 * d ^ 2 - 192 * b * c ^ 3 + 128 * b * c ^ 2 * d
      - 4 * b * c * d ^ 2 + 8 * c ^ 3 * d
  | 1 =>
    151552 * a ^ 3 * c + 1024 * a ^ 2 * b ^ 2 - 110592 * a ^ 2 * b * c
      + 3072 * a ^ 2 * b * d + 106496 * a ^ 2 * c ^ 2 + 14336 * a ^ 2 * c * d
      - 64 * a ^ 2 * d ^ 2 - 3072 * a * b ^ 2 * c - 2048 * a * b ^ 2 * d
      + 14336 * a * b * c ^ 2 - 6400 * a * b * c * d + 384 * a * b * d ^ 2
      - 9472 * a * c ^ 3 + 6912 * a * c ^ 2 * d + 192 * a * c * d ^ 2
      - 64 * b ^ 3 * d - 64 * b ^ 2 * c ^ 2 + 384 * b ^ 2 * c * d
      - 192 * b ^ 2 * d ^ 2 - 192 * b * c ^ 2 * d + 128 * b * c * d ^ 2
      + 4 * b * d ^ 3 + 4 * c ^ 2 * d ^ 2
  | 2 =>
    -(49152 * a ^ 3 * b) + 294912 * a ^ 3 * c + 2048 * a ^ 3 * d
      + 16384 * a ^ 2 * b ^ 2 - 198656 * a ^ 2 * b * c - 6144 * a ^ 2 * b * d
      + 159744 * a ^ 2 * c ^ 2 + 33792 * a ^ 2 * c * d + 1024 * a * b ^ 3
      - 12288 * a * b ^ 2 * c + 33792 * a * b * c ^ 2 - 16384 * a * b * c * d
      + 64 * a * b * d ^ 2 - 18432 * a * c ^ 3 + 12416 * a * c ^ 2 * d
      + 768 * a * c * d ^ 2 + 64 * b ^ 2 * c * d - 192 * b ^ 2 * d ^ 2
      - 128 * b * c ^ 3 + 384 * b * c ^ 2 * d - 192 * c ^ 3 * d
      + 64 * c ^ 2 * d ^ 2 + 4 * c * d ^ 3
  | 3 =>
    -(98304 * a ^ 3 * b) - 1081344 * a ^ 3 * c - 32768 * a ^ 3 * d
      + 24576 * a ^ 2 * b ^ 2 + 753664 * a ^ 2 * b * c + 20480 * a ^ 2 * b * d
      - 585728 * a ^ 2 * c ^ 2 - 141312 * a ^ 2 * c * d - 1536 * a ^ 2 * d ^ 2
      + 47104 * a * b ^ 2 * c - 141312 * a * b * c ^ 2 + 73728 * a * b * c * d
      + 67584 * a * c ^ 3 - 47104 * a * c ^ 2 * d - 2944 * a * c * d ^ 2
      + 256 * b ^ 4 - 1536 * b ^ 2 * c ^ 2 + 736 * b ^ 2 * d ^ 2
      + 2048 * b * c ^ 3 - 1280 * b * c ^ 2 * d - 384 * c ^ 3 * d
      + 96 * c ^ 2 * d ^ 2 + d ^ 4

lemma delta_scale (lam : ℚ) (k : Fin 4 → ℚ) (j : Fin 4) :
    delta j (fun i => lam * k i) = lam ^ 4 * delta j k := by
  fin_cases j <;> (unfold delta; ring)

lemma delta_intCast (v : Fin 4 → ℤ) (j : Fin 4) :
    delta j (fun i => (v i : ℚ)) = (deltaZ j v : ℚ) := by
  fin_cases j <;> (unfold delta deltaZ; push_cast; ring)

/-- Linear involution M_T on the Kummer surface representing translation by T = [(0, 0) - ∞]. -/
def M_T (k : Fin 4 → ℚ) : Fin 4 → ℚ :=
  vec4 (-k 2) (-k 3) (16 * k 0) (16 * k 1)

/-- Integer version of M_T. -/
def M_TZ (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  vec4 (-v 2) (-v 3) (16 * v 0) (16 * v 1)

lemma M_T_scale (lam : ℚ) (k : Fin 4 → ℚ) (j : Fin 4) :
    M_T (fun i => lam * k i) j = lam * M_T k j := by
  fin_cases j <;> simp [M_T, vec4] <;> ring

lemma M_T_intCast (v : Fin 4 → ℤ) (j : Fin 4) :
    M_T (fun i => (v i : ℚ)) j = (M_TZ v j : ℚ) := by
  fin_cases j <;> simp [M_T, M_TZ, vec4]

/-- Symmetric integer biquadratic forms B_P2_Z i j v for translation by P2 = [(2, 8) - ∞]. -/
def B_P2_Z (i j : Fin 4) (v : Fin 4 → ℤ) : ℤ :=
  let a := v 0; let b := v 1; let c := v 2; let d := v 3
  match i, j with
  | 0, 0 => 16 * a ^ 2 - 16 * a * b + 8 * a * c + 4 * b ^ 2 - 4 * b * c + c ^ 2
  | 0, 1 | 1, 0 =>
    -(64 * a ^ 2) + 80 * a * b - 48 * a * c + 4 * a * d + 8 * b ^ 2 - 4 * b * c - 2 * b * d + c * d
  | 0, 2 | 2, 0 =>
    64 * a ^ 2 - 32 * a * b + 64 * a * c + 8 * a * d + 8 * b * c - 4 * b * d - 4 * c ^ 2 + 2 * c * d
  | 0, 3 | 3, 0 =>
    64 * a * b + 64 * a * c + 16 * a * d - 32 * b ^ 2 - 16 * b * c - 8 * b * d + 48 * c ^ 2 + 4 * c * d
  | 1, 1 => -(2304 * a ^ 2) + 128 * a * b - 96 * a * d + 16 * b ^ 2 - 8 * b * d + d ^ 2
  | 1, 2 | 2, 1 =>
    -(768 * a ^ 2) - 64 * a * b + 64 * a * c - 16 * a * d + 16 * b * c - 8 * b * d - 4 * c * d + 2 * d ^ 2
  | 1, 3 | 3, 1 =>
    -(768 * a * b) + 2304 * a * c - 64 * a * d - 64 * b ^ 2 - 64 * b * c + 64 * b * d + 48 * c * d + 4 * d ^ 2
  | 2, 2 => 256 * a ^ 2 - 128 * a * c + 64 * a * d + 16 * c ^ 2 - 16 * c * d + 4 * d ^ 2
  | 2, 3 | 3, 2 =>
    256 * a * b + 768 * a * c + 64 * a * d - 64 * b * c + 32 * b * d - 64 * c ^ 2 + 80 * c * d + 8 * d ^ 2
  | 3, 3 => 256 * b ^ 2 + 1536 * b * c + 128 * b * d - 2304 * c ^ 2 + 128 * c * d + 16 * d ^ 2

/-- Symmetric rational biquadratic forms B_P2 i j k for translation by P2 = [(2, 8) - ∞]. -/
def B_P2 (i j : Fin 4) (k : Fin 4 → ℚ) : ℚ :=
  let a := k 0; let b := k 1; let c := k 2; let d := k 3
  match i, j with
  | 0, 0 => 16 * a ^ 2 - 16 * a * b + 8 * a * c + 4 * b ^ 2 - 4 * b * c + c ^ 2
  | 0, 1 | 1, 0 =>
    -(64 * a ^ 2) + 80 * a * b - 48 * a * c + 4 * a * d + 8 * b ^ 2 - 4 * b * c - 2 * b * d + c * d
  | 0, 2 | 2, 0 =>
    64 * a ^ 2 - 32 * a * b + 64 * a * c + 8 * a * d + 8 * b * c - 4 * b * d - 4 * c ^ 2 + 2 * c * d
  | 0, 3 | 3, 0 =>
    64 * a * b + 64 * a * c + 16 * a * d - 32 * b ^ 2 - 16 * b * c - 8 * b * d + 48 * c ^ 2 + 4 * c * d
  | 1, 1 => -(2304 * a ^ 2) + 128 * a * b - 96 * a * d + 16 * b ^ 2 - 8 * b * d + d ^ 2
  | 1, 2 | 2, 1 =>
    -(768 * a ^ 2) - 64 * a * b + 64 * a * c - 16 * a * d + 16 * b * c - 8 * b * d - 4 * c * d + 2 * d ^ 2
  | 1, 3 | 3, 1 =>
    -(768 * a * b) + 2304 * a * c - 64 * a * d - 64 * b ^ 2 - 64 * b * c + 64 * b * d + 48 * c * d + 4 * d ^ 2
  | 2, 2 => 256 * a ^ 2 - 128 * a * c + 64 * a * d + 16 * c ^ 2 - 16 * c * d + 4 * d ^ 2
  | 2, 3 | 3, 2 =>
    256 * a * b + 768 * a * c + 64 * a * d - 64 * b * c + 32 * b * d - 64 * c ^ 2 + 80 * c * d + 8 * d ^ 2
  | 3, 3 => 256 * b ^ 2 + 1536 * b * c + 128 * b * d - 2304 * c ^ 2 + 128 * c * d + 16 * d ^ 2

lemma B_P2_symm (i j : Fin 4) (k : Fin 4 → ℚ) : B_P2 i j k = B_P2 j i k := by
  fin_cases i <;> fin_cases j <;> rfl

lemma B_P2_scale (lam : ℚ) (k : Fin 4 → ℚ) (i j : Fin 4) :
    B_P2 i j (fun idx => lam * k idx) = lam ^ 2 * B_P2 i j k := by
  fin_cases i <;> fin_cases j <;> (unfold B_P2; ring)

lemma B_P2_intCast (v : Fin 4 → ℤ) (i j : Fin 4) :
    B_P2 i j (fun idx => (v idx : ℚ)) = (B_P2_Z i j v : ℚ) := by
  fin_cases i <;> fin_cases j <;> (unfold B_P2 B_P2_Z; push_cast; ring)

private def hom4Eval (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 a b c d : ℤ) : ℤ :=
  c0 * (d ^ 4) + c1 * (c * d ^ 3) + c2 * (c ^ 2 * d ^ 2) + c3 * (c ^ 3 * d) + c4 * (c ^ 4)
  + c5 * (b * d ^ 3) + c6 * (b * c * d ^ 2) + c7 * (b * c ^ 2 * d) + c8 * (b * c ^ 3) + c9 * (b ^ 2 * d ^ 2)
  + c10 * (b ^ 2 * c * d) + c11 * (b ^ 2 * c ^ 2) + c12 * (b ^ 3 * d) + c13 * (b ^ 3 * c) + c14 * (b ^ 4)
  + c15 * (a * d ^ 3) + c16 * (a * c * d ^ 2) + c17 * (a * c ^ 2 * d) + c18 * (a * c ^ 3) + c19 * (a * b * d ^ 2)
  + c20 * (a * b * c * d) + c21 * (a * b * c ^ 2) + c22 * (a * b ^ 2 * d) + c23 * (a * b ^ 2 * c) + c24 * (a * b ^ 3)
  + c25 * (a ^ 2 * d ^ 2) + c26 * (a ^ 2 * c * d) + c27 * (a ^ 2 * c ^ 2) + c28 * (a ^ 2 * b * d) + c29 * (a ^ 2 * b * c)
  + c30 * (a ^ 2 * b ^ 2) + c31 * (a ^ 3 * d) + c32 * (a ^ 3 * c) + c33 * (a ^ 3 * b) + c34 * (a ^ 4)

private lemma abs_monom4_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    ∀ e0 e1 e2 e3 : ℕ, e0 + e1 + e2 + e3 = 4 →
      |a ^ e0 * b ^ e1 * c ^ e2 * d ^ e3| ≤ V ^ 4 := by
  intro e0 e1 e2 e3 he
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
  have h0 : |a| ^ e0 ≤ V ^ e0 := pow_le_pow_left₀ (abs_nonneg a) ha e0
  have h1 : |b| ^ e1 ≤ V ^ e1 := pow_le_pow_left₀ (abs_nonneg b) hb e1
  have h2 : |c| ^ e2 ≤ V ^ e2 := pow_le_pow_left₀ (abs_nonneg c) hc e2
  have h3 : |d| ^ e3 ≤ V ^ e3 := pow_le_pow_left₀ (abs_nonneg d) hd e3
  have h01 : |a| ^ e0 * |b| ^ e1 ≤ V ^ e0 * V ^ e1 :=
    mul_le_mul h0 h1 (pow_nonneg (abs_nonneg b) _) (pow_nonneg hV _)
  have h012 : |a| ^ e0 * |b| ^ e1 * |c| ^ e2 ≤ V ^ e0 * V ^ e1 * V ^ e2 :=
    mul_le_mul h01 h2 (pow_nonneg (abs_nonneg c) _) (mul_nonneg (pow_nonneg hV _) (pow_nonneg hV _))
  have h0123 : |a| ^ e0 * |b| ^ e1 * |c| ^ e2 * |d| ^ e3 ≤ V ^ e0 * V ^ e1 * V ^ e2 * V ^ e3 :=
    mul_le_mul h012 h3 (pow_nonneg (abs_nonneg d) _) (mul_nonneg (mul_nonneg (pow_nonneg hV _) (pow_nonneg hV _)) (pow_nonneg hV _))
  calc |a| ^ e0 * |b| ^ e1 * |c| ^ e2 * |d| ^ e3
      ≤ V ^ e0 * V ^ e1 * V ^ e2 * V ^ e3 := h0123
    _ = V ^ (e0 + e1 + e2 + e3) := by rw [← pow_add, ← pow_add, ← pow_add]
    _ = V ^ 4 := by rw [he]

private lemma abs_mul_monom4_le {co a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V)
    {e0 e1 e2 e3 : ℕ} (he : e0 + e1 + e2 + e3 = 4) :
    |co * (a ^ e0 * b ^ e1 * c ^ e2 * d ^ e3)| ≤ |co| * V ^ 4 := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_monom4_le hV ha hb hc hd e0 e1 e2 e3 he) (abs_nonneg co)

private lemma abs_hom4Eval_le (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 a b c d V : ℤ) (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |hom4Eval c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 a b c d| ≤ (|c0| + |c1| + |c2| + |c3| + |c4| + |c5| + |c6| + |c7| + |c8| + |c9| + |c10| + |c11| + |c12| + |c13| + |c14| + |c15| + |c16| + |c17| + |c18| + |c19| + |c20| + |c21| + |c22| + |c23| + |c24| + |c25| + |c26| + |c27| + |c28| + |c29| + |c30| + |c31| + |c32| + |c33| + |c34|) * V ^ 4 := by
  unfold hom4Eval
  have ht0 : |c0 * (d ^ 4)| ≤ |c0| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c0) hV ha hb hc hd (e0 := 0) (e1 := 0) (e2 := 0) (e3 := 4) (by decide)
  have ht1 : |c1 * (c * d ^ 3)| ≤ |c1| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c1) hV ha hb hc hd (e0 := 0) (e1 := 0) (e2 := 1) (e3 := 3) (by decide)
  have ht2 : |c2 * (c ^ 2 * d ^ 2)| ≤ |c2| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c2) hV ha hb hc hd (e0 := 0) (e1 := 0) (e2 := 2) (e3 := 2) (by decide)
  have ht3 : |c3 * (c ^ 3 * d)| ≤ |c3| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c3) hV ha hb hc hd (e0 := 0) (e1 := 0) (e2 := 3) (e3 := 1) (by decide)
  have ht4 : |c4 * (c ^ 4)| ≤ |c4| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c4) hV ha hb hc hd (e0 := 0) (e1 := 0) (e2 := 4) (e3 := 0) (by decide)
  have ht5 : |c5 * (b * d ^ 3)| ≤ |c5| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c5) hV ha hb hc hd (e0 := 0) (e1 := 1) (e2 := 0) (e3 := 3) (by decide)
  have ht6 : |c6 * (b * c * d ^ 2)| ≤ |c6| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c6) hV ha hb hc hd (e0 := 0) (e1 := 1) (e2 := 1) (e3 := 2) (by decide)
  have ht7 : |c7 * (b * c ^ 2 * d)| ≤ |c7| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c7) hV ha hb hc hd (e0 := 0) (e1 := 1) (e2 := 2) (e3 := 1) (by decide)
  have ht8 : |c8 * (b * c ^ 3)| ≤ |c8| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c8) hV ha hb hc hd (e0 := 0) (e1 := 1) (e2 := 3) (e3 := 0) (by decide)
  have ht9 : |c9 * (b ^ 2 * d ^ 2)| ≤ |c9| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c9) hV ha hb hc hd (e0 := 0) (e1 := 2) (e2 := 0) (e3 := 2) (by decide)
  have ht10 : |c10 * (b ^ 2 * c * d)| ≤ |c10| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c10) hV ha hb hc hd (e0 := 0) (e1 := 2) (e2 := 1) (e3 := 1) (by decide)
  have ht11 : |c11 * (b ^ 2 * c ^ 2)| ≤ |c11| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c11) hV ha hb hc hd (e0 := 0) (e1 := 2) (e2 := 2) (e3 := 0) (by decide)
  have ht12 : |c12 * (b ^ 3 * d)| ≤ |c12| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c12) hV ha hb hc hd (e0 := 0) (e1 := 3) (e2 := 0) (e3 := 1) (by decide)
  have ht13 : |c13 * (b ^ 3 * c)| ≤ |c13| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c13) hV ha hb hc hd (e0 := 0) (e1 := 3) (e2 := 1) (e3 := 0) (by decide)
  have ht14 : |c14 * (b ^ 4)| ≤ |c14| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c14) hV ha hb hc hd (e0 := 0) (e1 := 4) (e2 := 0) (e3 := 0) (by decide)
  have ht15 : |c15 * (a * d ^ 3)| ≤ |c15| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c15) hV ha hb hc hd (e0 := 1) (e1 := 0) (e2 := 0) (e3 := 3) (by decide)
  have ht16 : |c16 * (a * c * d ^ 2)| ≤ |c16| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c16) hV ha hb hc hd (e0 := 1) (e1 := 0) (e2 := 1) (e3 := 2) (by decide)
  have ht17 : |c17 * (a * c ^ 2 * d)| ≤ |c17| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c17) hV ha hb hc hd (e0 := 1) (e1 := 0) (e2 := 2) (e3 := 1) (by decide)
  have ht18 : |c18 * (a * c ^ 3)| ≤ |c18| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c18) hV ha hb hc hd (e0 := 1) (e1 := 0) (e2 := 3) (e3 := 0) (by decide)
  have ht19 : |c19 * (a * b * d ^ 2)| ≤ |c19| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c19) hV ha hb hc hd (e0 := 1) (e1 := 1) (e2 := 0) (e3 := 2) (by decide)
  have ht20 : |c20 * (a * b * c * d)| ≤ |c20| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c20) hV ha hb hc hd (e0 := 1) (e1 := 1) (e2 := 1) (e3 := 1) (by decide)
  have ht21 : |c21 * (a * b * c ^ 2)| ≤ |c21| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c21) hV ha hb hc hd (e0 := 1) (e1 := 1) (e2 := 2) (e3 := 0) (by decide)
  have ht22 : |c22 * (a * b ^ 2 * d)| ≤ |c22| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c22) hV ha hb hc hd (e0 := 1) (e1 := 2) (e2 := 0) (e3 := 1) (by decide)
  have ht23 : |c23 * (a * b ^ 2 * c)| ≤ |c23| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c23) hV ha hb hc hd (e0 := 1) (e1 := 2) (e2 := 1) (e3 := 0) (by decide)
  have ht24 : |c24 * (a * b ^ 3)| ≤ |c24| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c24) hV ha hb hc hd (e0 := 1) (e1 := 3) (e2 := 0) (e3 := 0) (by decide)
  have ht25 : |c25 * (a ^ 2 * d ^ 2)| ≤ |c25| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c25) hV ha hb hc hd (e0 := 2) (e1 := 0) (e2 := 0) (e3 := 2) (by decide)
  have ht26 : |c26 * (a ^ 2 * c * d)| ≤ |c26| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c26) hV ha hb hc hd (e0 := 2) (e1 := 0) (e2 := 1) (e3 := 1) (by decide)
  have ht27 : |c27 * (a ^ 2 * c ^ 2)| ≤ |c27| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c27) hV ha hb hc hd (e0 := 2) (e1 := 0) (e2 := 2) (e3 := 0) (by decide)
  have ht28 : |c28 * (a ^ 2 * b * d)| ≤ |c28| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c28) hV ha hb hc hd (e0 := 2) (e1 := 1) (e2 := 0) (e3 := 1) (by decide)
  have ht29 : |c29 * (a ^ 2 * b * c)| ≤ |c29| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c29) hV ha hb hc hd (e0 := 2) (e1 := 1) (e2 := 1) (e3 := 0) (by decide)
  have ht30 : |c30 * (a ^ 2 * b ^ 2)| ≤ |c30| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c30) hV ha hb hc hd (e0 := 2) (e1 := 2) (e2 := 0) (e3 := 0) (by decide)
  have ht31 : |c31 * (a ^ 3 * d)| ≤ |c31| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c31) hV ha hb hc hd (e0 := 3) (e1 := 0) (e2 := 0) (e3 := 1) (by decide)
  have ht32 : |c32 * (a ^ 3 * c)| ≤ |c32| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c32) hV ha hb hc hd (e0 := 3) (e1 := 0) (e2 := 1) (e3 := 0) (by decide)
  have ht33 : |c33 * (a ^ 3 * b)| ≤ |c33| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c33) hV ha hb hc hd (e0 := 3) (e1 := 1) (e2 := 0) (e3 := 0) (by decide)
  have ht34 : |c34 * (a ^ 4)| ≤ |c34| * V ^ 4 := by
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using abs_mul_monom4_le (co := c34) hV ha hb hc hd (e0 := 4) (e1 := 0) (e2 := 0) (e3 := 0) (by decide)
  have hchain : ∀ x y A B : ℤ, |x| ≤ A → |y| ≤ B → |x + y| ≤ A + B := fun x y A B hx hy => (abs_add_le x y).trans (Int.add_le_add hx hy)
  have htot :=
    hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (hchain _ _ _ _ (ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9) ht10) ht11) ht12) ht13) ht14) ht15) ht16) ht17) ht18) ht19) ht20) ht21) ht22) ht23) ht24) ht25) ht26) ht27) ht28) ht29) ht30) ht31) ht32) ht33) ht34
  calc _ ≤ _ := htot
    _ = _ := by ring

def certA_0_0 (a b c d : ℤ) : ℤ :=
  hom4Eval 882 (-8113) (-45814) 74928 (-1032388) 4698 40128 12104 2092832 (-41908) 36272 (-1386912) (-32160) 0 225792 (-21504) (-11216) (-322720) (-2070528) 5552 271360 3417600 (-1305600) 2170112 (-2322688) (-1044896) 2582016 1321088 (-1729664) 4000256 (-15169024) (-5714432) 1474560 (-4018176) 83901440 a b c d
def certA_0_1 (a b c d : ℤ) : ℤ :=
  hom4Eval (-14) 18 (-1791) (-10260) (-1069) 105 2682 8874 34976 (-1245) 2304 (-63216) (-1680) 32160 (-3584) (-2394) 7140 (-9888) (-256032) (-1152) 25248 319104 (-24480) (-114240) 23040 (-58096) 165504 79008 (-92832) 465408 (-540416) (-252416) 164352 (-168960) 2773760 a b c d
def certA_0_2 (a b c d : ℤ) : ℤ :=
  hom4Eval 65 0 6222 (-7894) 89624 (-18) (-8269) 22224 (-292592) 4488 (-25920) 342288 8352 (-149968) 16640 8413 (-19968) 42864 333696 15552 (-93024) (-504160) 101584 116736 36864 186768 (-431456) (-380672) 412416 (-907008) 1390080 601856 (-325632) 1174016 (-7628800) a b c d
def certA_0_3 (a b c d : ℤ) : ℤ :=
  hom4Eval 0 (-260) (-4104) 5424 (-70461) 56 5320 378 177664 (-4221) 1216 (-170240) (-896) 56448 0 (-3528) 5940 (-19648) (-224480) (-8000) 51744 471232 (-112768) (-95040) (-66560) (-84224) 222400 274080 (-210848) 412672 (-1198080) (-106496) 52736 (-233472) 5686016 a b c d
def certB_0 (a b c d : ℤ) : ℤ :=
  70041 * d ^ 4 - 347744 * c * d ^ 3 + 1000340 * c ^ 2 * d ^ 2 - 1590112 * c ^ 3 * d + 281140 * b * d ^ 3 - 2508944 * b * c * d ^ 2 + 4904768 * b * c ^ 2 * d - 42442496 * b * c ^ 3 + 1060640 * b ^ 2 * d ^ 2 - 2486912 * b ^ 2 * c * d + 90438080 * b ^ 2 * c ^ 2 - 197440 * b ^ 3 * d - 66588928 * b ^ 3 * c + 17930496 * b ^ 4 + 2536720 * a * d ^ 3 - 8354240 * a * c * d ^ 2 + 683520 * a * c ^ 2 * d + 60868352 * a * c ^ 3 + 9186688 * a * b * d ^ 2 - 34482944 * a * b * c * d - 183365120 * a * b * c ^ 2 + 14338304 * a * b ^ 2 * d + 222141440 * a * b ^ 2 * c - 93347840 * a * b ^ 3 + 22010304 * a ^ 2 * d ^ 2 - 59207168 * a ^ 2 * c * d - 169316352 * a ^ 2 * c ^ 2 + 106728448 * a ^ 2 * b * d - 161931264 * a ^ 2 * b * c + 99193856 * a ^ 2 * b ^ 2 - 217976832 * a ^ 3 * d + 28020736 * a ^ 3 * c + 47489024 * a ^ 3 * b + 180355072 * a ^ 4
lemma cert_eq_0 (a b c d : ℤ) :
    46170898432 * a ^ 8 =
      certA_0_0 a b c d * deltaZ 0 (vec4 a b c d) + certA_0_1 a b c d * deltaZ 1 (vec4 a b c d) +
      certA_0_2 a b c d * deltaZ 2 (vec4 a b c d) + certA_0_3 a b c d * deltaZ 3 (vec4 a b c d) +
      certB_0 a b c d * KHomZ a b c d := by
  unfold certA_0_0 certA_0_1 certA_0_2 certA_0_3 certB_0 hom4Eval deltaZ vec4 KHomZ
  ring

lemma abs_certA_0_0_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_0_0 a b c d| ≤ 137909363 * V ^ 4 := by
  unfold certA_0_0
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_0_1_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_0_1 a b c d| ≤ 5707448 * V ^ 4 := by
  unfold certA_0_1
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_0_2_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_0_2 a b c d| ≤ 15686129 * V ^ 4 := by
  unfold certA_0_2
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_0_3_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_0_3 a b c d| ≤ 10036652 * V ^ 4 := by
  unfold certA_0_3
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

def certA_1_0 (a b c d : ℤ) : ℤ :=
  hom4Eval 40478 (-81677) 3147624 (-14105424) (-45505004) (-62344) (-3852896) 25854072 155455136 2369412 (-14495440) (-150716800) 1010816 24386048 30650880 39648 10503792 39901280 161651584 (-10037456) 16377216 (-253478912) 21552640 142493952 (-24079616) (-60293504) 234379264 85464448 (-152004480) 1127905792 (-509384704) (-1492150784) 782649344 80130048 (-11649281024) a b c d
def certA_1_1 (a b c d : ℤ) : ℤ :=
  hom4Eval 3247 (-31642) (-126247) 365936 (-1633860) (-20271) (-57352) 411288 3270592 39820 (-546496) (-1629712) 100080 (-933504) 850176 54376 (-1815744) 7257088 6283584 (-385600) (-12238016) (-6879232) 854144 14072832 (-5526016) (-2663952) (-20316160) 93779072 (-6580608) (-76263424) (-48867072) (-65612800) (-100537344) 22016000 (-418268160) a b c d
def certA_1_2 (a b c d : ℤ) : ℤ :=
  hom4Eval (-2583) 147 (-207632) 1112722 4354794 30736 840039 (-4085396) (-15600144) (-520630) 3528624 20000048 (-739072) (-9682064) 435456 113513 121304 (-10497904) (-11435584) 1134768 22820192 5474208 (-8913008) (-2307456) (-900352) 10039472 7120800 (-108335936) 8712512 121861888 26449920 185999616 148046848 (-100789760) 1114827264 a b c d
def certA_1_3 (a b c d : ℤ) : ℤ :=
  hom4Eval 0 10332 151736 (-863944) (-3165543) (-12988) (-250080) 1844366 12627840 208601 (-1364800) (-16414912) 212544 7662720 44032 (-161912) 1232860 (-1624640) 14186848 (-1049664) 5150176 (-25909824) 713472 13851200 (-1741824) (-7722560) 19133376 (-23135776) (-12460256) 81597440 (-31895552) (-130713600) 69765632 (-3549184) (-810379008) a b c d
def certB_1 (a b c d : ℤ) : ℤ :=
  2590563 * d ^ 4 - 13938216 * c * d ^ 3 + 26452272 * c ^ 2 * d ^ 2 - 15408032 * c ^ 3 * d + 7414416 * b * d ^ 3 + 95992144 * b * c * d ^ 2 - 399430400 * b * c ^ 2 * d - 1696515072 * b * c ^ 3 - 95945184 * b ^ 2 * d ^ 2 + 650302336 * b ^ 2 * c * d + 5758871040 * b ^ 2 * c ^ 2 - 211953920 * b ^ 3 * d - 5913905920 * b ^ 3 * c + 2129093376 * b ^ 4 + 155166896 * a * d ^ 3 - 335128960 * a * c * d ^ 2 + 2378817536 * a * c ^ 2 * d - 851045376 * a * c ^ 3 + 254907264 * a * b * d ^ 2 + 479033856 * a * b * c * d + 2424477184 * a * b * c ^ 2 - 869471488 * a * b ^ 2 * d + 76191744 * a * b ^ 2 * c - 850536448 * a * b ^ 3 + 3456591360 * a ^ 2 * d ^ 2 + 568890880 * a ^ 2 * c * d + 12071800832 * a ^ 2 * c ^ 2 + 256716800 * a ^ 2 * b * d + 30764302336 * a ^ 2 * b * c - 13235048448 * a ^ 2 * b ^ 2 + 27144241152 * a ^ 3 * d + 13616726016 * a ^ 3 * c - 3944456192 * a ^ 3 * b
lemma cert_eq_1 (a b c d : ℤ) :
    11272192 * b ^ 8 =
      certA_1_0 a b c d * deltaZ 0 (vec4 a b c d) + certA_1_1 a b c d * deltaZ 1 (vec4 a b c d) +
      certA_1_2 a b c d * deltaZ 2 (vec4 a b c d) + certA_1_3 a b c d * deltaZ 3 (vec4 a b c d) +
      certB_1 a b c d * KHomZ a b c d := by
  unfold certA_1_0 certA_1_1 certA_1_2 certA_1_3 certB_1 hom4Eval deltaZ vec4 KHomZ
  ring

lemma abs_certA_1_0_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_1_0 a b c d| ≤ 17325493539 * V ^ 4 := by
  unfold certA_1_0
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_1_1_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_1_1 a b c d| ≤ 920291447 * V ^ 4 := by
  unfold certA_1_1
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_1_2_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_1_2 a b c d| ≤ 1957042392 * V ^ 4 := by
  unfold certA_1_2
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_1_3_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_1_3 a b c d| ≤ 1300809242 * V ^ 4 := by
  unfold certA_1_3
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

def certA_2_0 (a b c d : ℤ) : ℤ :=
  hom4Eval 29 (-722) (-9756) (-88992) 1295743 (-220) 10240 172674 (-1657024) 4479 (-74912) 300992 (-39488) 344064 7424 0 (-60) 45568 1986208 (-44192) (-328032) (-178496) 499712 (-1989696) 60928 (-41024) 657088 678688 (-1226784) 434176 943104 (-1258496) (-125440) 417792 (-16482560) a b c d
def certA_2_1 (a b c d : ℤ) : ℤ :=
  hom4Eval 7 (-149) (-3919) 7208 22064 105 (-700) 4880 (-40608) 1232 (-4976) 16688 (-1680) 2624 1792 220 (-2768) (-88224) 163008 (-1520) (-8896) (-55168) (-7232) 44288 (-56576) 11568 98432 (-1063424) (-127232) 1104384 (-921344) 342528 1324032 (-612352) 2600960 a b c d
def certA_2_2 (a b c d : ℤ) : ℤ :=
  hom4Eval 1 144 (-475) 12460 (-115531) (-283) 9650 (-51098) 232160 (-6203) 38496 (-119600) (-3536) (-992) 256 1022 1052 18848 (-274016) (-2976) 204640 7936 (-123680) 185920 0 35920 (-64768) 885344 49568 (-80384) 81152 365056 (-629248) (-5120) 996608 a b c d
def certA_2_3 (a b c d : ℤ) : ℤ :=
  hom4Eval 0 (-4) (-668) (-6376) 89283 (-28) 948 16826 (-165312) 3 (-11968) 80896 448 1856 0 (-116) 1140 (-11264) 214048 (-2752) 8096 (-202944) 12480 (-18240) (-1024) (-5120) 45888 24224 (-64416) 81920 (-23552) (-91136) 114176 (-10240) (-867584) a b c d
def certB_2 (a b c d : ℤ) : ℤ :=
  2969 * d ^ 4 - 21716 * c * d ^ 3 - 609568 * c ^ 2 * d ^ 2 + 1736776 * c ^ 3 * d + 704512 * c ^ 4 - 32576 * b * d ^ 3 + 1538556 * b * c * d ^ 2 - 9646080 * b * c ^ 2 * d + 51143104 * b * c ^ 3 - 656544 * b ^ 2 * d ^ 2 + 10361536 * b ^ 2 * c * d - 60105024 * b ^ 2 * c ^ 2 - 3779584 * b ^ 3 * d + 21364672 * b ^ 3 * c + 760064 * b ^ 4 + 289796 * a * d ^ 3 - 547200 * a * c * d ^ 2 + 5504576 * a * c ^ 2 * d - 61167616 * a * c ^ 3 - 1312064 * a * b * d ^ 2 + 6805120 * a * b * c * d + 136189056 * a * b * c ^ 2 + 1187904 * a * b ^ 2 * d - 79718400 * a * b ^ 2 * c - 1233920 * a * b ^ 3 + 8322752 * a ^ 2 * d ^ 2 + 12031104 * a ^ 2 * c * d + 71577600 * a ^ 2 * c ^ 2 - 30867456 * a ^ 2 * b * d + 62921728 * a ^ 2 * b * c + 843776 * a ^ 2 * b ^ 2 + 78767104 * a ^ 3 * d - 23232512 * a ^ 3 * c - 9943040 * a ^ 3 * b
lemma cert_eq_2 (a b c d : ℤ) :
    704512 * c ^ 8 =
      certA_2_0 a b c d * deltaZ 0 (vec4 a b c d) + certA_2_1 a b c d * deltaZ 1 (vec4 a b c d) +
      certA_2_2 a b c d * deltaZ 2 (vec4 a b c d) + certA_2_3 a b c d * deltaZ 3 (vec4 a b c d) +
      certB_2 a b c d * KHomZ a b c d := by
  unfold certA_2_0 certA_2_1 certA_2_2 certA_2_3 certB_2 hom4Eval deltaZ vec4 KHomZ
  ring

lemma abs_certA_2_0_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_2_0 a b c d| ≤ 31404803 * V ^ 4 := by
  unfold certA_2_0
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_2_1_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_2_1 a b c d| ≤ 8742788 * V ^ 4 := by
  unfold certA_2_1
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_2_2_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_2_2 a b c d| ≤ 4604143 * V ^ 4 := by
  unfold certA_2_2
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_2_3_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_2_3 a b c d| ≤ 2174976 * V ^ 4 := by
  unfold certA_2_3
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

def certA_3_0 (a b c d : ℤ) : ℤ :=
  hom4Eval 66341 58651 (-4965953) 13484208 (-8377499) (-357393) (-10761984) 32365958 (-20968032) 6994853 (-35838896) 26419472 5704976 (-634368) (-3305216) (-1524128) 14959612 33792096 (-99908320) (-40296880) (-510407648) 886041920 212285440 (-549908416) 18184960 (-64003824) 398183744 (-79634336) (-779516000) (-2306999808) 43892480 (-659642880) (-1770541568) (-239161344) (-2144639744) a b c d
def certA_3_1 (a b c d : ℤ) : ℤ :=
  hom4Eval 8180 (-42057) (-51959) (-208814) (-1303802) (-6255) (-347601) 981380 584688 221238 (-713136) 3995040 324336 (-5577488) 2075136 352561 (-1605224) 6623056 8772864 (-874032) (-18621024) (-30011744) 5625104 40662656 (-13340928) 5029280 (-16574816) 82767168 (-15702080) (-145818880) 3246336 3928320 (-140365824) 18207232 (-333773312) a b c d
def certA_3_2 (a b c d : ℤ) : ℤ :=
  hom4Eval 3676 (-3517) 313391 (-1457534) 992938 66663 1364847 (-2218212) (-250000) (-968102) 3099984 (-651840) (-819312) 627184 (-155648) 452417 (-1013720) (-13821360) (-12422400) 5493840 62167200 (-27144032) (-26365168) 16586112 37632 9308736 (-28790624) (-63546176) 92145216 267246336 624384 67602688 233680896 12517888 254192128 a b c d
def certA_3_3 (a b c d : ℤ) : ℤ :=
  hom4Eval 172 (-14704) (-270428) 792448 (-672538) (-32720) (-880100) 2801076 (-1828288) 596838 (-3041920) 2839104 518784 (-826304) 0 (-265364) 380136 6172864 (-10626240) (-3357056) (-40588736) 66956416 17369408 (-39659136) 622592 (-5853248) 21913216 (-7640768) (-61866816) (-154369024) 1510400 (-42079232) (-126735360) (-14753792) (-172169728) a b c d
def certB_3 (a b c d : ℤ) : ℤ :=
  5823766 * d ^ 4 + 10125016 * c * d ^ 3 - 77189336 * c ^ 2 * d ^ 2 - 590504 * c ^ 3 * d + 11926888 * b * d ^ 3 + 160604564 * b * c * d ^ 2 - 222995200 * b * c ^ 2 * d - 104025920 * b * c ^ 3 - 136741760 * b ^ 2 * d ^ 2 + 343323776 * b ^ 2 * c * d + 178489792 * b ^ 2 * c ^ 2 - 97506944 * b ^ 3 * d - 106510016 * b ^ 3 * c + 24974848 * b ^ 4 + 221109100 * a * d ^ 3 + 348537728 * a * c * d ^ 2 - 4235559616 * a * c ^ 2 * d - 66324992 * a * c ^ 3 + 738718848 * a * b * d ^ 2 + 6074836352 * a * b * c * d + 757437824 * a * b * c ^ 2 - 3236075840 * a * b ^ 2 * d - 290732032 * a * b ^ 2 * c - 125642752 * a * b ^ 3 + 2480769472 * a ^ 2 * d ^ 2 + 2613024128 * a ^ 2 * c * d - 2784284672 * a ^ 2 * c ^ 2 + 9702092800 * a ^ 2 * b * d - 1056429056 * a ^ 2 * b * c + 246360064 * a ^ 2 * b ^ 2 + 1664414720 * a ^ 3 * d + 1061199872 * a ^ 3 * c - 151169024 * a ^ 3 * b
lemma cert_eq_3 (a b c d : ℤ) :
    172 * d ^ 8 =
      certA_3_0 a b c d * deltaZ 0 (vec4 a b c d) + certA_3_1 a b c d * deltaZ 1 (vec4 a b c d) +
      certA_3_2 a b c d * deltaZ 2 (vec4 a b c d) + certA_3_3 a b c d * deltaZ 3 (vec4 a b c d) +
      certB_3 a b c d * KHomZ a b c d := by
  unfold certA_3_0 certA_3_1 certA_3_2 certA_3_3 certB_3 hom4Eval deltaZ vec4 KHomZ
  ring

lemma abs_certA_3_0_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_3_0 a b c d| ≤ 11023828948 * V ^ 4 := by
  unfold certA_3_0
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_3_1_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_3_1 a b c d| ≤ 908343551 * V ^ 4 := by
  unfold certA_3_1
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_3_2_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_3_2 a b c d| ≤ 1208151801 * V ^ 4 := by
  unfold certA_3_2
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

lemma abs_certA_3_3_le {a b c d V : ℤ} (hV : 0 ≤ V)
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hc : |c| ≤ V) (hd : |d| ≤ V) :
    |certA_3_3 a b c d| ≤ 810004956 * V ^ 4 := by
  unfold certA_3_3
  refine (abs_hom4Eval_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d V hV ha hb hc hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hV 4)

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
