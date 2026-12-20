import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.KummerCert
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ideal-Equivalence Compatibility on the Kummer Surface of `FCurve`

This module establishes:
1. Kummer coordinates `kummerCoords`, `mumford_deg2_eqs`, `KHom_kummerCoords`, and
   irreducibility/nonvanishing of `qU` on `ℚ` and quadratic factors.
2. Elementary ideal theory in `CoordRing FCurve`: `mem_toIdeal_iff`, `IsDomain (CoordRing FCurve)`,
   uniqueness of reduced Mumford representatives (`mumford_eq_of_idealEquiv`), and ideal
   composition/squaring/reduction lemmas.
3. Full `IdealEquiv` compatibility theorems `kummerCoords_neg`, `kummerCoords_add_T`,
   `kummerCoords_add_P2`, and `kummerCoords_double`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial

/-! ## Section 1: Kummer Coordinates, Degree-2 Equations, and Nonvanishing of `qU` -/

/-- Projective Kummer surface coordinates of a reduced Mumford pair on `FCurve`. -/
noncomputable def kummerCoords (m : Mumford FCurve) : Fin 4 → ℚ :=
  if m.U.natDegree = 0 then
    vec4 0 0 0 1
  else if m.U.natDegree = 1 then
    let c := -m.U.coeff 0
    vec4 0 1 c (c ^ 2)
  else
    let s₁ := -m.U.coeff 1
    let s₂ := m.U.coeff 0
    let v₁ := m.V.coeff 1
    vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48))

lemma kummerCoords_ne_zero (m : Mumford FCurve) : ∃ i : Fin 4, kummerCoords m i ≠ 0 := by
  unfold kummerCoords
  split_ifs
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

lemma mumford_ext {F : Polynomial ℚ} {m₁ m₂ : Mumford F} (hU : m₁.U = m₂.U) (hV : m₁.V = m₂.V) :
    m₁ = m₂ := by
  cases m₁; cases m₂; simp_all

lemma eq_one_of_monic_deg_zero {U : Polynomial ℚ} (hmon : U.Monic) (hdeg : U.natDegree = 0) :
    U = 1 :=
  Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg

lemma eq_linear_of_monic_deg_one {U : Polynomial ℚ} (hmon : U.Monic) (hdeg : U.natDegree = 1) :
    U = Polynomial.X - Polynomial.C (-U.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · have h1 : U.coeff 1 = 1 := by
      rw [← hdeg]
      exact hmon.leadingCoeff
    simp [h1]
  · have hgt : U.natDegree < n + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X]

lemma eq_quadratic_of_monic_deg_two {U : Polynomial ℚ} (hmon : U.Monic) (hdeg : U.natDegree = 2) :
    U = Polynomial.X ^ 2 - Polynomial.C (-U.coeff 1) * Polynomial.X + Polynomial.C (U.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · have h2 : U.coeff 2 = 1 := by
      rw [← hdeg]
      exact hmon.leadingCoeff
    simp [Polynomial.coeff_X_pow, h2]
  · have hgt : U.natDegree < n + 3 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_X_pow]

lemma eq_const_of_deg_lt_one {V : Polynomial ℚ} (hdeg : V = 0 ∨ V.natDegree < 1) :
    V = Polynomial.C (V.coeff 0) := by
  rcases hdeg with rfl | hlt
  · simp
  · ext n
    rcases n with _ | n
    · simp
    · have hgt : V.natDegree < n + 1 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

lemma eq_linear_of_deg_lt_two {V : Polynomial ℚ} (hdeg : V = 0 ∨ V.natDegree < 2) :
    V = Polynomial.C (V.coeff 1) * Polynomial.X + Polynomial.C (V.coeff 0) := by
  rcases hdeg with rfl | hlt
  · simp
  · ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : V.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Explicit remainder equations for a degree-2 Mumford pair `(U, V)` on `FCurve`. -/
lemma mumford_deg2_eqs (m : Mumford FCurve) (hdeg : m.U.natDegree = 2) :
    let s₁ := -m.U.coeff 1
    let s₂ := m.U.coeff 0
    let v₁ := m.V.coeff 1
    let v₀ := m.V.coeff 0
    2 * v₁ * v₀ = s₁ ^ 4 + 16 * s₁ ^ 3 - 3 * s₁ ^ 2 * s₂ - 48 * s₁ ^ 2 - 32 * s₁ * s₂
        - s₁ * v₁ ^ 2 + 48 * s₁ + s₂ ^ 2 + 48 * s₂ - 16 ∧
    v₀ ^ 2 = -s₁ ^ 3 * s₂ - 16 * s₁ ^ 2 * s₂ + 2 * s₁ * s₂ ^ 2 + 48 * s₁ * s₂
        + 16 * s₂ ^ 2 + s₂ * v₁ ^ 2 - 48 * s₂ := by
  intro s₁ s₂ v₁ v₀
  have hU : m.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
    eq_quadratic_of_monic_deg_two m.monic hdeg
  have hV : m.V = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ :=
    eq_linear_of_deg_lt_two (by rcases m.degV with h | h; exact Or.inl h; exact Or.inr (by omega))
  let Q0 : Polynomial ℚ :=
    Polynomial.X ^ 3
      + Polynomial.C (s₁ + 16) * Polynomial.X ^ 2
      + Polynomial.C (s₁ ^ 2 + 16 * s₁ - s₂ - 48) * Polynomial.X
      + Polynomial.C (s₁ ^ 3 + 16 * s₁ ^ 2 - 2 * s₁ * s₂ - 48 * s₁ - 16 * s₂ - v₁ ^ 2 + 48)
  let c₁ : ℚ :=
    s₁ ^ 4 + 16 * s₁ ^ 3 - 3 * s₁ ^ 2 * s₂ - 48 * s₁ ^ 2 - 32 * s₁ * s₂
      - s₁ * v₁ ^ 2 + 48 * s₁ + s₂ ^ 2 + 48 * s₂ - 2 * v₀ * v₁ - 16
  let c₀ : ℚ :=
    -s₁ ^ 3 * s₂ - 16 * s₁ ^ 2 * s₂ + 2 * s₁ * s₂ ^ 2 + 48 * s₁ * s₂
      + 16 * s₂ ^ 2 + s₂ * v₁ ^ 2 - 48 * s₂ - v₀ ^ 2
  have hdiv_id : FCurve - m.V ^ 2 = m.U * Q0 + (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) := by
    rw [hU, hV]
    simp only [FCurve, qU, Q0, c₁, c₀, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hdvd_rem : m.U ∣ Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
    have h1 : Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ = (FCurve - m.V ^ 2) - m.U * Q0 := by
      rw [hdiv_id]; ring
    rw [h1]
    exact dvd_sub m.dvd (dvd_mul_right m.U Q0)
  have hrem_zero : Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ = 0 := by
    by_contra hne
    have hle : m.U.natDegree ≤ (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_rem hne
    have hdeg_rem : (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).natDegree ≤ 1 := by
      calc (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).natDegree
          ≤ max (Polynomial.C c₁ * Polynomial.X).natDegree (Polynomial.C c₀).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max Polynomial.X.natDegree 0 :=
            max_le_max (Polynomial.natDegree_C_mul_le c₁ Polynomial.X) (by simp)
        _ ≤ 1 := by simp
    omega
  have hc1 : c₁ = 0 := by
    have h := congrArg (fun p => p.coeff 1) hrem_zero
    simpa using h
  have hc0 : c₀ = 0 := by
    have h := congrArg (fun p => p.coeff 0) hrem_zero
    simpa using h
  constructor <;> linarith

/-- Every reduced Mumford pair on `FCurve` satisfies the Kummer quartic `KHom = 0`. -/
theorem KHom_kummerCoords (m : Mumford FCurve) : KHom (kummerCoords m) = 0 := by
  unfold kummerCoords
  split_ifs with h0 h1
  · unfold KHom
    simp [vec4]
  · unfold KHom
    simp only [vec4_0, vec4_1, vec4_2, vec4_3]
    ring
  · have h2 : m.U.natDegree = 2 := by have := m.degU; omega
    obtain ⟨hA, hB⟩ := mumford_deg2_eqs m h2
    set s₁ := -m.U.coeff 1
    set s₂ := m.U.coeff 0
    set v₁ := m.V.coeff 1
    set v₀ := m.V.coeff 0
    have helim : (2 * v₁ * v₀) ^ 2 - 4 * v₁ ^ 2 * v₀ ^ 2 = 0 := by ring
    rw [hA, hB] at helim
    have hK : KHom (vec4 1 s₁ s₂ (v₁ ^ 2 - (s₁ ^ 3 + 16 * s₁ ^ 2 - s₁ * s₂ - 48 * s₁ + 48))) =
        (s₁ ^ 4 + 16 * s₁ ^ 3 - 3 * s₁ ^ 2 * s₂ - 48 * s₁ ^ 2 - 32 * s₁ * s₂
          - s₁ * v₁ ^ 2 + 48 * s₁ + s₂ ^ 2 + 48 * s₂ - 16) ^ 2
        - 4 * v₁ ^ 2 * (-s₁ ^ 3 * s₂ - 16 * s₁ ^ 2 * s₂ + 2 * s₁ * s₂ ^ 2 + 48 * s₁ * s₂
          + 16 * s₂ ^ 2 + s₂ * v₁ ^ 2 - 48 * s₂) := by
      unfold KHom
      simp only [vec4_0, vec4_1, vec4_2, vec4_3]
      ring
    rw [hK, helim]

private lemma zmod3_quartic_eq_zero :
    ∀ a b : ZMod 3, a ^ 4 + 16 * a ^ 3 * b - 48 * a ^ 2 * b ^ 2 + 48 * a * b ^ 3 - 16 * b ^ 4 = 0 →
      a = 0 ∧ b = 0 := by
  decide

/-- `qU(u) = u^4 + 16 u^3 - 48 u^2 + 48 u - 16` has no rational roots (proved mod 3). -/
lemma qU_eval_ne_zero (c : ℚ) : qU.eval c ≠ 0 := by
  intro hev
  have hval : c ^ 4 + 16 * c ^ 3 - 48 * c ^ 2 + 48 * c - 16 = 0 := by
    simp only [qU, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
    linarith
  set p : ℤ := c.num
  set q : ℕ := c.den
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hc_eq : c = (p : ℚ) / (q : ℚ) := (Rat.num_div_den c).symm
  rw [hc_eq] at hval
  have hint_q : ((p ^ 4 + 16 * p ^ 3 * (q : ℤ) - 48 * p ^ 2 * (q : ℤ) ^ 2 +
      48 * p * (q : ℤ) ^ 3 - 16 * (q : ℤ) ^ 4 : ℤ) : ℚ) = 0 := by
    have hmul : (q : ℚ) ^ 4 * (((p : ℚ) / (q : ℚ)) ^ 4 + 16 * ((p : ℚ) / (q : ℚ)) ^ 3 -
        48 * ((p : ℚ) / (q : ℚ)) ^ 2 + 48 * ((p : ℚ) / (q : ℚ)) - 16) = 0 := by
      rw [hval, mul_zero]
    have heq : (q : ℚ) ^ 4 * (((p : ℚ) / (q : ℚ)) ^ 4 + 16 * ((p : ℚ) / (q : ℚ)) ^ 3 -
        48 * ((p : ℚ) / (q : ℚ)) ^ 2 + 48 * ((p : ℚ) / (q : ℚ)) - 16) =
        ((p ^ 4 + 16 * p ^ 3 * (q : ℤ) - 48 * p ^ 2 * (q : ℤ) ^ 2 +
          48 * p * (q : ℤ) ^ 3 - 16 * (q : ℤ) ^ 4 : ℤ) : ℚ) := by
      push_cast; field_simp
    rw [← heq]
    exact hmul
  have hint : p ^ 4 + 16 * p ^ 3 * (q : ℤ) - 48 * p ^ 2 * (q : ℤ) ^ 2 +
      48 * p * (q : ℤ) ^ 3 - 16 * (q : ℤ) ^ 4 = 0 := Int.cast_eq_zero.mp hint_q
  have hz3 : (p : ZMod 3) ^ 4 + 16 * (p : ZMod 3) ^ 3 * (q : ZMod 3) -
      48 * (p : ZMod 3) ^ 2 * (q : ZMod 3) ^ 2 + 48 * (p : ZMod 3) * (q : ZMod 3) ^ 3 -
      16 * (q : ZMod 3) ^ 4 = 0 := by
    have h := congrArg (Int.cast (R := ZMod 3)) hint
    simpa using h
  obtain ⟨hp3, hq3⟩ := zmod3_quartic_eq_zero _ _ hz3
  have hdvd_p : 3 ∣ p.natAbs := by
    have h1 : (3 : ℤ) ∣ p := (ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp hp3
    exact Int.natCast_dvd.mp h1
  have hdvd_q : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp hq3
  have hcop : Nat.Coprime p.natAbs q := c.reduced
  have h3dvd1 : 3 ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd_p hdvd_q
  norm_num at h3dvd1

lemma FEval_eq_zero_iff (c : ℚ) : FEval c = 0 ↔ c = 0 := by
  constructor
  · intro h
    unfold FEval at h
    rcases mul_eq_zero.mp h with hc | hq
    · exact hc
    · exfalso
      apply qU_eval_ne_zero c
      simp only [qU, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      linarith
  · rintro rfl
    unfold FEval; ring

private lemma zmod3_sextic_eq_zero :
    ∀ a b : ZMod 3, -(a ^ 6) - 48 * a ^ 5 * b - 672 * a ^ 4 * b ^ 2 - 1024 * a ^ 3 * b ^ 3 +
      21440 * a ^ 2 * b ^ 4 - 50176 * a * b ^ 5 + 35072 * b ^ 6 = 0 →
      a = 0 ∧ b = 0 := by
  decide

private lemma resolvent_ne_zero (s₁ : ℚ) :
    -(s₁ ^ 6) - 48 * s₁ ^ 5 - 672 * s₁ ^ 4 - 1024 * s₁ ^ 3 +
      21440 * s₁ ^ 2 - 50176 * s₁ + 35072 ≠ 0 := by
  intro hval
  set p : ℤ := s₁.num
  set q : ℕ := s₁.den
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s₁.den_nz
  have hs_eq : s₁ = (p : ℚ) / (q : ℚ) := (Rat.num_div_den s₁).symm
  rw [hs_eq] at hval
  have hint_q : ((-(p ^ 6) - 48 * p ^ 5 * (q : ℤ) - 672 * p ^ 4 * (q : ℤ) ^ 2 -
      1024 * p ^ 3 * (q : ℤ) ^ 3 + 21440 * p ^ 2 * (q : ℤ) ^ 4 -
      50176 * p * (q : ℤ) ^ 5 + 35072 * (q : ℤ) ^ 6 : ℤ) : ℚ) = 0 := by
    have hmul : (q : ℚ) ^ 6 * (-(((p : ℚ) / (q : ℚ)) ^ 6) - 48 * ((p : ℚ) / (q : ℚ)) ^ 5 -
        672 * ((p : ℚ) / (q : ℚ)) ^ 4 - 1024 * ((p : ℚ) / (q : ℚ)) ^ 3 +
        21440 * ((p : ℚ) / (q : ℚ)) ^ 2 - 50176 * ((p : ℚ) / (q : ℚ)) + 35072) = 0 := by
      rw [hval, mul_zero]
    have heq : (q : ℚ) ^ 6 * (-(((p : ℚ) / (q : ℚ)) ^ 6) - 48 * ((p : ℚ) / (q : ℚ)) ^ 5 -
        672 * ((p : ℚ) / (q : ℚ)) ^ 4 - 1024 * ((p : ℚ) / (q : ℚ)) ^ 3 +
        21440 * ((p : ℚ) / (q : ℚ)) ^ 2 - 50176 * ((p : ℚ) / (q : ℚ)) + 35072) =
        ((-(p ^ 6) - 48 * p ^ 5 * (q : ℤ) - 672 * p ^ 4 * (q : ℤ) ^ 2 -
          1024 * p ^ 3 * (q : ℤ) ^ 3 + 21440 * p ^ 2 * (q : ℤ) ^ 4 -
          50176 * p * (q : ℤ) ^ 5 + 35072 * (q : ℤ) ^ 6 : ℤ) : ℚ) := by
      push_cast; field_simp
    rw [← heq]
    exact hmul
  have hint : -(p ^ 6) - 48 * p ^ 5 * (q : ℤ) - 672 * p ^ 4 * (q : ℤ) ^ 2 -
      1024 * p ^ 3 * (q : ℤ) ^ 3 + 21440 * p ^ 2 * (q : ℤ) ^ 4 -
      50176 * p * (q : ℤ) ^ 5 + 35072 * (q : ℤ) ^ 6 = 0 := Int.cast_eq_zero.mp hint_q
  have hz3 : -((p : ZMod 3) ^ 6) - 48 * (p : ZMod 3) ^ 5 * (q : ZMod 3) -
      672 * (p : ZMod 3) ^ 4 * (q : ZMod 3) ^ 2 - 1024 * (p : ZMod 3) ^ 3 * (q : ZMod 3) ^ 3 +
      21440 * (p : ZMod 3) ^ 2 * (q : ZMod 3) ^ 4 - 50176 * (p : ZMod 3) * (q : ZMod 3) ^ 5 +
      35072 * (q : ZMod 3) ^ 6 = 0 := by
    have h := congrArg (Int.cast (R := ZMod 3)) hint
    simpa using h
  obtain ⟨hp3, hq3⟩ := zmod3_sextic_eq_zero _ _ hz3
  have hdvd_p : 3 ∣ p.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp hp3)
  have hdvd_q : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp hq3
  have h3dvd1 : 3 ∣ 1 := s₁.reduced ▸ Nat.dvd_gcd hdvd_p hdvd_q
  norm_num at h3dvd1

/-- For any degree-2 Mumford pair with `s₂ ≠ 0`, the resultant `Res(U, V)` is nonzero
    (hence `U` and `V` are coprime). -/
lemma resultant_ne_zero_of_mumford_deg2 (m : Mumford FCurve) (hdeg : m.U.natDegree = 2)
    (hs2 : m.U.coeff 0 ≠ 0) :
    let s₁ := -m.U.coeff 1
    let s₂ := m.U.coeff 0
    let v₁ := m.V.coeff 1
    let v₀ := m.V.coeff 0
    s₂ * v₁ ^ 2 + s₁ * v₁ * v₀ + v₀ ^ 2 ≠ 0 := by
  intro s₁ s₂ v₁ v₀ hres
  obtain ⟨hA, hB⟩ := mumford_deg2_eqs m hdeg
  change 2 * v₁ * v₀ = s₁ ^ 4 + 16 * s₁ ^ 3 - 3 * s₁ ^ 2 * s₂ - 48 * s₁ ^ 2 - 32 * s₁ * s₂
    - s₁ * v₁ ^ 2 + 48 * s₁ + s₂ ^ 2 + 48 * s₂ - 16 at hA
  change v₀ ^ 2 = -s₁ ^ 3 * s₂ - 16 * s₁ ^ 2 * s₂ + 2 * s₁ * s₂ ^ 2 + 48 * s₁ * s₂
    + 16 * s₂ ^ 2 + s₂ * v₁ ^ 2 - 48 * s₂ at hB
  by_cases hv1 : v₁ = 0
  · rw [hv1] at hres hA hB
    have hv0 : v₀ = 0 := by nlinarith
    rw [hv0] at hA hB
    have hc1 : s₁ ^ 4 + 16 * s₁ ^ 3 - 3 * s₁ ^ 2 * s₂ - 48 * s₁ ^ 2 - 32 * s₁ * s₂ +
        48 * s₁ + s₂ ^ 2 + 48 * s₂ - 16 = 0 := by linarith
    have hc0_mul : s₂ * (-s₁ ^ 3 - 16 * s₁ ^ 2 + 2 * s₁ * s₂ + 48 * s₁ + 16 * s₂ - 48) = 0 := by
      linarith
    have hc0 : -s₁ ^ 3 - 16 * s₁ ^ 2 + 2 * s₁ * s₂ + 48 * s₁ + 16 * s₂ - 48 = 0 :=
      (mul_eq_zero.mp hc0_mul).resolve_left hs2
    have hsext : -(s₁ ^ 6) - 48 * s₁ ^ 5 - 672 * s₁ ^ 4 - 1024 * s₁ ^ 3 +
        21440 * s₁ ^ 2 - 50176 * s₁ + 35072 = 0 := by
      linear_combination
        4 * (s₁ + 8) ^ 2 * hc1 -
        (-5 * s₁ ^ 3 - 96 * s₁ ^ 2 + 2 * s₁ * s₂ - 464 * s₁ + 16 * s₂ + 816) * hc0
    exact resolvent_ne_zero s₁ hsext
  · set c := -v₀ / v₁
    have hU : m.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
      eq_quadratic_of_monic_deg_two m.monic hdeg
    have hV : m.V = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ :=
      eq_linear_of_deg_lt_two (by rcases m.degV with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hUc : m.U.eval c = 0 := by
      rw [hU]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      have h1 : v₁ ^ 2 * (c ^ 2 - s₁ * c + s₂) = s₂ * v₁ ^ 2 + s₁ * v₁ * v₀ + v₀ ^ 2 := by
        dsimp only [c]; field_simp; ring
      have h2 : v₁ ^ 2 * (c ^ 2 - s₁ * c + s₂) = 0 := by rw [h1, hres]
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hv1)
    have hVc : m.V.eval c = 0 := by
      rw [hV]
      simp only [eval_add, eval_mul, eval_X, eval_C]
      dsimp only [c]; field_simp; ring
    obtain ⟨q, hq⟩ := m.dvd
    have hFc : FEval c = 0 := by
      have hev := congrArg (Polynomial.eval c) hq
      rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hVc, Polynomial.eval_mul, hUc] at hev
      linarith
    have hc0 : c = 0 := (FEval_eq_zero_iff c).mp hFc
    have hv0 : v₀ = 0 := by
      dsimp only [c] at hc0
      have := (div_eq_zero_iff.mp hc0).resolve_right hv1
      linarith
    rw [hv0] at hres
    have hmul0 : s₂ * v₁ ^ 2 = 0 := by linarith
    exact hs2 ((mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero 2 hv1))

lemma isCoprime_of_mumford_deg2_s2_ne_zero (m : Mumford FCurve) (hdeg : m.U.natDegree = 2)
    (hs2 : m.U.coeff 0 ≠ 0) : IsCoprime m.U m.V := by
  set s₁ := -m.U.coeff 1
  set s₂ := m.U.coeff 0
  set v₁ := m.V.coeff 1
  set v₀ := m.V.coeff 0
  have hres : s₂ * v₁ ^ 2 + s₁ * v₁ * v₀ + v₀ ^ 2 ≠ 0 :=
    resultant_ne_zero_of_mumford_deg2 m hdeg hs2
  have hU : m.U = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
    eq_quadratic_of_monic_deg_two m.monic hdeg
  have hV : m.V = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ :=
    eq_linear_of_deg_lt_two (by rcases m.degV with h | h; exact Or.inl h; exact Or.inr (by omega))
  set r := s₂ * v₁ ^ 2 + s₁ * v₁ * v₀ + v₀ ^ 2
  refine ⟨Polynomial.C (v₁ ^ 2 / r),
    Polynomial.C (-v₁ / r) * Polynomial.X + Polynomial.C ((s₁ * v₁ + v₀) / r), ?_⟩
  rw [hU, hV]
  have hr_poly : Polynomial.C r ≠ (0 : Polynomial ℚ) := by simpa using hres
  have hmul : Polynomial.C r *
      (Polynomial.C (v₁ ^ 2 / r) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) +
      (Polynomial.C (-v₁ / r) * Polynomial.X + Polynomial.C ((s₁ * v₁ + v₀) / r)) *
        (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀)) = Polynomial.C r * 1 := by
    have h1 : Polynomial.C r * Polynomial.C (v₁ ^ 2 / r) = Polynomial.C (v₁ ^ 2) := by
      rw [← map_mul, mul_div_cancel₀ _ hres]
    have h2 : Polynomial.C r * Polynomial.C (-v₁ / r) = Polynomial.C (-v₁) := by
      rw [← map_mul, mul_div_cancel₀ _ hres]
    have h3 : Polynomial.C r * Polynomial.C ((s₁ * v₁ + v₀) / r) = Polynomial.C (s₁ * v₁ + v₀) := by
      rw [← map_mul, mul_div_cancel₀ _ hres]
    have hdist : Polynomial.C r *
        (Polynomial.C (v₁ ^ 2 / r) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) +
        (Polynomial.C (-v₁ / r) * Polynomial.X + Polynomial.C ((s₁ * v₁ + v₀) / r)) *
          (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀)) =
        (Polynomial.C r * Polynomial.C (v₁ ^ 2 / r)) * (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂) +
        ((Polynomial.C r * Polynomial.C (-v₁ / r)) * Polynomial.X + (Polynomial.C r * Polynomial.C ((s₁ * v₁ + v₀) / r))) *
          (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) := by ring
    rw [hdist, h1, h2, h3]
    simp only [r, map_add, map_mul, map_pow, map_neg]
    ring
  exact mul_left_cancel₀ hr_poly hmul

/-! ## Section 2: Elementary Ideal Theory in `CoordRing FCurve` -/

/-- Shorthand for `CoordRing.ofPoly` specialized to `FCurve`. -/
noncomputable abbrev ofP : Polynomial ℚ →+* CoordRing FCurve := CoordRing.ofPoly

/-- Shorthand for `CoordRing.genW` specialized to `FCurve`. -/
noncomputable abbrev wGen : CoordRing FCurve := CoordRing.genW

@[simp] lemma genW_re_eq {F : Polynomial ℚ} : (CoordRing.genW : CoordRing F).re = 0 := rfl
@[simp] lemma genW_im_eq {F : Polynomial ℚ} : (CoordRing.genW : CoordRing F).im = 1 := rfl
@[simp] lemma ofPoly_re_eq {F : Polynomial ℚ} (p : Polynomial ℚ) : (CoordRing.ofPoly p : CoordRing F).re = p := rfl
@[simp] lemma ofPoly_im_eq {F : Polynomial ℚ} (p : Polynomial ℚ) : (CoordRing.ofPoly p : CoordRing F).im = 0 := rfl

/-- 2-torsion ideal `T = ⟨X, w⟩` corresponding to `[(0, 0) - ∞]` on `FCurve`. -/
noncomputable def T_ideal : Ideal (CoordRing FCurve) :=
  pointIdeal (0 : ℚ) (0 : ℚ)

/-- Base generator ideal `P2 = ⟨X - 2, w - 8⟩` corresponding to `[(2, 8) - ∞]` on `FCurve`. -/
noncomputable def P2_ideal : Ideal (CoordRing FCurve) :=
  pointIdeal (2 : ℚ) (8 : ℚ)

/-- Opposite generator ideal `-P2 = ⟨X - 2, w + 8⟩` corresponding to `[(2, -8) - ∞]` on `FCurve`. -/
noncomputable def negP2_ideal : Ideal (CoordRing FCurve) :=
  pointIdeal (2 : ℚ) (-8 : ℚ)

/-- Translated generator ideal `P2 + T`. -/
noncomputable def P2T_ideal : Ideal (CoordRing FCurve) :=
  P2_ideal * T_ideal

lemma FCurve_eq_expanded :
    FCurve = Polynomial.X ^ 5 + Polynomial.C (16 : ℚ) * Polynomial.X ^ 4
      + Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3 + Polynomial.C (48 : ℚ) * Polynomial.X ^ 2
      + Polynomial.C (-16 : ℚ) * Polynomial.X := by
  simp only [FCurve, qU]
  ring

lemma FCurve_coeff_five : FCurve.coeff 5 = 1 := by
  rw [FCurve_eq_expanded]
  simp [Polynomial.coeff_X_pow]

lemma FCurve_natDegree : FCurve.natDegree = 5 := by
  apply le_antisymm
  · rw [FCurve_eq_expanded]
    have h5 : (Polynomial.X ^ 5 : Polynomial ℚ).natDegree ≤ 5 := by simp
    have h4 : (Polynomial.C (16 : ℚ) * Polynomial.X ^ 4).natDegree ≤ 5 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h3 : (Polynomial.C (-48 : ℚ) * Polynomial.X ^ 3).natDegree ≤ 5 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (Polynomial.C (48 : ℚ) * Polynomial.X ^ 2).natDegree ≤ 5 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h1 : (Polynomial.C (-16 : ℚ) * Polynomial.X).natDegree ≤ 5 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le
          (Polynomial.natDegree_add_le_of_degree_le h5 h4) h3) h2) h1
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [FCurve_coeff_five]; norm_num)

lemma FCurve_ne_zero : FCurve ≠ 0 := by
  intro h
  have := FCurve_coeff_five
  rw [h, Polynomial.coeff_zero] at this
  norm_num at this

/-- Odd-vs-even degree obstruction: `p^2 - q^2 * FCurve = 0` forces `p = 0 ∧ q = 0`. -/
lemma normPoly_eq_zero_iff (z : CoordRing FCurve) : CoordRing.normPoly z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold CoordRing.normPoly at h
    have hq : z.im = 0 := by
      by_contra hq_ne
      have hsq : z.re ^ 2 = z.im ^ 2 * FCurve := sub_eq_zero.mp h
      have hq2_ne : z.im ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
      have hrhs_deg : (z.im ^ 2 * FCurve).natDegree = 2 * z.im.natDegree + 5 := by
        rw [Polynomial.natDegree_mul hq2_ne FCurve_ne_zero, Polynomial.natDegree_pow, FCurve_natDegree]
      have hp_ne : z.re ≠ 0 := by
        intro hp0
        rw [hp0, zero_pow (by norm_num)] at hsq
        exact mul_ne_zero hq2_ne FCurve_ne_zero hsq.symm
      have hlhs_deg : (z.re ^ 2).natDegree = 2 * z.re.natDegree := by
        rw [Polynomial.natDegree_pow]
      have hdeg_eq := congrArg Polynomial.natDegree hsq
      rw [hlhs_deg, hrhs_deg] at hdeg_eq
      omega
    rw [hq, zero_pow (by norm_num), zero_mul, sub_zero] at h
    have hp : z.re = 0 := mul_self_eq_zero.mp (by rwa [← sq])
    exact CoordRing.ext hp hq
  · rintro rfl
    simp [CoordRing.normPoly]

instance coordRing_FCurve_noZeroDivisors : NoZeroDivisors (CoordRing FCurve) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have hn : CoordRing.normPoly (x * y) = 0 := by rw [hxy]; simp [CoordRing.normPoly]
    rw [CoordRing.normPoly_mul] at hn
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((normPoly_eq_zero_iff x).mp hx)
    · exact Or.inr ((normPoly_eq_zero_iff y).mp hy)

instance coordRing_FCurve_isDomain : IsDomain (CoordRing FCurve) :=
  NoZeroDivisors.to_isDomain _

lemma ofPoly_eq_zero_iff {F : Polynomial ℚ} (p : Polynomial ℚ) :
    (CoordRing.ofPoly p : CoordRing F) = 0 ↔ p = 0 := by
  constructor
  · intro h; exact congrArg CoordRing.re h
  · rintro rfl; rfl

lemma conj_ne_zero {x : CoordRing FCurve} (hx : x ≠ 0) : CoordRing.conj x ≠ 0 := by
  intro hc
  apply hx
  apply CoordRing.ext
  · simpa [CoordRing.conj] using congrArg CoordRing.re hc
  · have := congrArg CoordRing.im hc
    simpa [CoordRing.conj] using this

lemma idealEquiv_refl {F : Polynomial ℚ} (I : Ideal (CoordRing F)) : IdealEquiv I I :=
  ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩

lemma idealEquiv_symm {F : Polynomial ℚ} {I J : Ideal (CoordRing F)} (h : IdealEquiv I J) :
    IdealEquiv J I := by
  obtain ⟨a, b, ha, hb, heq⟩ := h
  exact ⟨b, a, hb, ha, heq.symm⟩

lemma idealEquiv_trans {I J K : Ideal (CoordRing FCurve)}
    (h1 : IdealEquiv I J) (h2 : IdealEquiv J K) : IdealEquiv I K := by
  obtain ⟨a₁, b₁, ha₁, hb₁, heq₁⟩ := h1
  obtain ⟨a₂, b₂, ha₂, hb₂, heq₂⟩ := h2
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero ha₁ ha₂, mul_ne_zero hb₁ hb₂, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    mul_assoc, mul_comm (Ideal.span {a₂}) I, ← mul_assoc, heq₁, mul_assoc,
    mul_comm J (Ideal.span {a₂}), heq₂, ← mul_assoc]

lemma idealEquiv_mul {I₁ I₂ J₁ J₂ : Ideal (CoordRing FCurve)}
    (h1 : IdealEquiv I₁ J₁) (h2 : IdealEquiv I₂ J₂) : IdealEquiv (I₁ * I₂) (J₁ * J₂) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, heq₁⟩ := h1
  obtain ⟨a₂, b₂, ha₂, hb₂, heq₂⟩ := h2
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero ha₁ ha₂, mul_ne_zero hb₁ hb₂, ?_⟩
  calc Ideal.span {a₁ * a₂} * (I₁ * I₂)
      = (Ideal.span {a₁} * I₁) * (Ideal.span {a₂} * I₂) := by
        rw [← Ideal.span_singleton_mul_span_singleton]; ring
    _ = (Ideal.span {b₁} * J₁) * (Ideal.span {b₂} * J₂) := by rw [heq₁, heq₂]
    _ = Ideal.span {b₁ * b₂} * (J₁ * J₂) := by
        rw [← Ideal.span_singleton_mul_span_singleton]; ring

lemma idealEquiv_of_mul_span_singleton {I J : Ideal (CoordRing FCurve)}
    {c : CoordRing FCurve} (hc : c ≠ 0) (h : Ideal.span {c} * I = J) : IdealEquiv I J :=
  ⟨c, 1, hc, one_ne_zero, by simpa using h⟩

/-- Concrete membership criterion for any Mumford-type ideal `⟨U, w - V⟩` with `U ∣ F - V^2`. -/
theorem mem_span_pair_iff {F : Polynomial ℚ} {U V : Polynomial ℚ} (hdvd : U ∣ F - V ^ 2)
    (z : CoordRing F) :
    z ∈ Ideal.span ({CoordRing.ofPoly U, CoordRing.genW - CoordRing.ofPoly V} : Set (CoordRing F)) ↔
      U ∣ z.re + z.im * V := by
  constructor
  · intro hz
    let J : Ideal (CoordRing F) :=
      { carrier := {x | U ∣ x.re + x.im * V}, add_mem' := fun {x y} hx hy => by
          change U ∣ (x.re + y.re) + (x.im + y.im) * V
          have heq : (x.re + y.re) + (x.im + y.im) * V = (x.re + x.im * V) + (y.re + y.im * V) := by ring
          rw [heq]; exact dvd_add hx hy
        zero_mem' := by change U ∣ 0 + 0 * V; simp
        smul_mem' := fun r {x} hx => by
          change U ∣ (r.re * x.re + r.im * x.im * F) + (r.re * x.im + r.im * x.re) * V
          have heq : (r.re * x.re + r.im * x.im * F) + (r.re * x.im + r.im * x.re) * V =
              (r.re + r.im * V) * (x.re + x.im * V) + (r.im * x.im) * (F - V ^ 2) := by ring
          rw [heq]
          exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hdvd _) }
    have hle : Ideal.span ({CoordRing.ofPoly U, CoordRing.genW - CoordRing.ofPoly V} : Set (CoordRing F)) ≤ J := by
      rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · change U ∣ U + 0 * V; simp
      · change U ∣ (0 - V) + (1 - 0) * V; simp
    exact hle hz
  · rintro ⟨h, hh⟩
    have hdecomp : z = CoordRing.ofPoly h * CoordRing.ofPoly U +
        CoordRing.ofPoly z.im * (CoordRing.genW - CoordRing.ofPoly V) := by
      apply CoordRing.ext
      · simp only [CoordRing.add_re, CoordRing.mul_re, CoordRing.sub_re, CoordRing.ofPoly,
          CoordRing.genW, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_mul, add_zero,
          zero_sub]
        have : z.re = h * U - z.im * V := by linear_combination hh
        rw [this]; ring
      · simp only [CoordRing.add_im, CoordRing.mul_im, CoordRing.sub_im, CoordRing.ofPoly,
          CoordRing.genW, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        ring
    rw [hdecomp]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))

/-- Concrete membership criterion for `m.toIdeal`. -/
theorem mem_toIdeal_iff {F : Polynomial ℚ} (m : Mumford F) (z : CoordRing F) :
    z ∈ m.toIdeal ↔ m.U ∣ z.re + z.im * m.V :=
  mem_span_pair_iff m.dvd z

private lemma mem_span_singleton_mul_iff {R : Type*} [CommRing R] {c : R} {I : Ideal R} {z : R} :
    z ∈ Ideal.span {c} * I ↔ ∃ y ∈ I, z = c * y := by
  constructor
  · intro hz
    let J : Ideal R :=
      { carrier := {x | ∃ y ∈ I, x = c * y}, add_mem' := fun {x₁ x₂} ⟨y₁, hy₁, hx₁⟩ ⟨y₂, hy₂, hx₂⟩ =>
          ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by rw [hx₁, hx₂, mul_add]⟩
        zero_mem' := ⟨0, I.zero_mem, by ring⟩
        smul_mem' := fun r {x} ⟨y, hy, hx⟩ =>
          ⟨r * y, I.mul_mem_left r hy, by rw [hx]; ring⟩ }
    have hle : Ideal.span {c} * I ≤ J := by
      rw [Ideal.mul_le]
      intro r hr s hs
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨t, rfl⟩ := hr
      exact ⟨t * s, I.mul_mem_left t hs, by ring⟩
    exact hle hz
  · rintro ⟨y, hy, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hy

/-- Uniqueness of reduced Mumford representatives in `CoordRing FCurve`:
    `IdealEquiv m₁.toIdeal m₂.toIdeal → m₁ = m₂`. -/
theorem mumford_eq_of_idealEquiv {m₁ m₂ : Mumford FCurve}
    (h : IdealEquiv m₁.toIdeal m₂.toIdeal) : m₁ = m₂ := by
  obtain ⟨a, b, ha, hb, heq⟩ := h
  set x : CoordRing FCurve := a * CoordRing.conj b
  set d : Polynomial ℚ := CoordRing.normPoly b
  have hx_ne : x ≠ 0 := mul_ne_zero ha (conj_ne_zero hb)
  have hd_ne : d ≠ 0 := fun h0 => hb ((normPoly_eq_zero_iff b).mp h0)
  have hxd : Ideal.span {x} * m₁.toIdeal = Ideal.span {ofP d} * m₂.toIdeal := by
    have hmul := congrArg (fun I => Ideal.span {CoordRing.conj b} * I) heq
    have h1 : Ideal.span {CoordRing.conj b} * (Ideal.span {a} * m₁.toIdeal) =
        Ideal.span {x} * m₁.toIdeal := by
      rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, mul_comm (CoordRing.conj b) a]
    have h2 : Ideal.span {CoordRing.conj b} * (Ideal.span {b} * m₂.toIdeal) =
        Ideal.span {ofP d} * m₂.toIdeal := by
      rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, mul_comm (CoordRing.conj b) b,
        CoordRing.mul_conj]
    rw [← h1, ← h2]
    exact hmul
  -- Express generators of `x * I₁` in `d * I₂` and vice versa.
  have h1_mem : x * ofP m₁.U ∈ Ideal.span {ofP d} * m₂.toIdeal := by
    rw [← hxd]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (Or.inl rfl))
  have h2_mem : x * (wGen - ofP m₁.V) ∈ Ideal.span {ofP d} * m₂.toIdeal := by
    rw [← hxd]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (Or.inr rfl))
  have h3_mem : ofP d * ofP m₂.U ∈ Ideal.span {x} * m₁.toIdeal := by
    rw [hxd]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (Or.inl rfl))
  have h4_mem : ofP d * (wGen - ofP m₂.V) ∈ Ideal.span {x} * m₁.toIdeal := by
    rw [hxd]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (Or.inr rfl))
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := mem_span_singleton_mul_iff.mp h1_mem
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := mem_span_singleton_mul_iff.mp h2_mem
  obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := mem_span_singleton_mul_iff.mp h3_mem
  obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := mem_span_singleton_mul_iff.mp h4_mem
  obtain ⟨α₁, hα₁⟩ := (mem_toIdeal_iff m₂ y₁).mp hy₁_mem
  obtain ⟨α₂, hα₂⟩ := (mem_toIdeal_iff m₂ y₂).mp hy₂_mem
  obtain ⟨γ₁, hγ₁⟩ := (mem_toIdeal_iff m₁ z₁).mp hz₁_mem
  obtain ⟨γ₂, hγ₂⟩ := (mem_toIdeal_iff m₁ z₂).mp hz₂_mem
  -- 2x2 determinant equations over `ℚ[X]`.
  have hdet1 : CoordRing.normPoly x * m₁.U = d ^ 2 * (α₁ * y₂.im - α₂ * y₁.im) * m₂.U := by
    have hr1 : x.re * m₁.U = d * y₁.re := by
      have := congrArg CoordRing.re hy₁_eq; simpa [ofP, CoordRing.ofPoly] using this
    have hi1 : x.im * m₁.U = d * y₁.im := by
      have := congrArg CoordRing.im hy₁_eq; simpa [ofP, CoordRing.ofPoly] using this
    have hr2 : -(x.re * m₁.V) + x.im * FCurve = d * y₂.re := by
      have := congrArg CoordRing.re hy₂_eq; simpa using this
    have hi2 : x.re - x.im * m₁.V = d * y₂.im := by
      have := congrArg CoordRing.im hy₂_eq; simpa [sub_eq_add_neg] using this
    have hre_y1 : y₁.re = m₂.U * α₁ - y₁.im * m₂.V := by linear_combination hα₁
    have hre_y2 : y₂.re = m₂.U * α₂ - y₂.im * m₂.V := by linear_combination hα₂
    unfold CoordRing.normPoly
    calc (x.re ^ 2 - x.im ^ 2 * FCurve) * m₁.U
        = (x.re * m₁.U) * (x.re - x.im * m₁.V) - (x.im * m₁.U) * (-(x.re * m₁.V) + x.im * FCurve) := by ring
      _ = (d * y₁.re) * (d * y₂.im) - (d * y₁.im) * (d * y₂.re) := by rw [hr1, hi1, hr2, hi2]
      _ = d ^ 2 * ((m₂.U * α₁ - y₁.im * m₂.V) * y₂.im - y₁.im * (m₂.U * α₂ - y₂.im * m₂.V)) := by
        rw [hre_y1, hre_y2]; ring
      _ = d ^ 2 * (α₁ * y₂.im - α₂ * y₁.im) * m₂.U := by ring
  have hdet2 : d ^ 2 * m₂.U = CoordRing.normPoly x * (γ₁ * z₂.im - γ₂ * z₁.im) * m₁.U := by
    have hr3 : d * m₂.U = x.re * z₁.re + x.im * z₁.im * FCurve := by
      have := congrArg CoordRing.re hz₁_eq; simpa [ofP, CoordRing.ofPoly] using this
    have hi3 : 0 = x.re * z₁.im + x.im * z₁.re := by
      have := congrArg CoordRing.im hz₁_eq; simpa [ofP, CoordRing.ofPoly] using this
    have hr4 : -(d * m₂.V) = x.re * z₂.re + x.im * z₂.im * FCurve := by
      have := congrArg CoordRing.re hz₂_eq; simpa using this
    have hi4 : d = x.re * z₂.im + x.im * z₂.re := by
      have := congrArg CoordRing.im hz₂_eq; simpa using this
    have hre_z1 : z₁.re = m₁.U * γ₁ - z₁.im * m₁.V := by linear_combination hγ₁
    have hre_z2 : z₂.re = m₁.U * γ₂ - z₂.im * m₁.V := by linear_combination hγ₂
    unfold CoordRing.normPoly
    calc d ^ 2 * m₂.U
        = (d * m₂.U) * d - 0 * (-(d * m₂.V)) := by ring
      _ = (x.re * z₁.re + x.im * z₁.im * FCurve) * (x.re * z₂.im + x.im * z₂.re) -
          (x.re * z₁.im + x.im * z₁.re) * (x.re * z₂.re + x.im * z₂.im * FCurve) := by
        rw [hr3, hr4, hi3, hi4]
      _ = (x.re ^ 2 - x.im ^ 2 * FCurve) * (z₁.re * z₂.im - z₁.im * z₂.re) := by ring
      _ = (x.re ^ 2 - x.im ^ 2 * FCurve) *
          ((m₁.U * γ₁ - z₁.im * m₁.V) * z₂.im - z₁.im * (m₁.U * γ₂ - z₂.im * m₁.V)) := by
        rw [hre_z1, hre_z2]
      _ = (x.re ^ 2 - x.im ^ 2 * FCurve) * (γ₁ * z₂.im - γ₂ * z₁.im) * m₁.U := by ring
  -- Deduce `det(M) = α₁ * y₂.im - α₂ * y₁.im` is a nonzero constant!
  have hprod_one : (α₁ * y₂.im - α₂ * y₁.im) * (γ₁ * z₂.im - γ₂ * z₁.im) = 1 := by
    have hnx_ne : CoordRing.normPoly x ≠ 0 := fun h0 => hx_ne ((normPoly_eq_zero_iff x).mp h0)
    have hm1_ne : m₁.U ≠ 0 := m₁.monic.ne_zero
    have hm2_ne : m₂.U ≠ 0 := m₂.monic.ne_zero
    have hnz : CoordRing.normPoly x * d ^ 2 * m₁.U * m₂.U ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hnx_ne (pow_ne_zero 2 hd_ne)) hm1_ne) hm2_ne
    have hmul : (CoordRing.normPoly x * d ^ 2 * m₁.U * m₂.U) *
        ((α₁ * y₂.im - α₂ * y₁.im) * (γ₁ * z₂.im - γ₂ * z₁.im)) =
        (CoordRing.normPoly x * d ^ 2 * m₁.U * m₂.U) * 1 := by
      calc (CoordRing.normPoly x * d ^ 2 * m₁.U * m₂.U) *
            ((α₁ * y₂.im - α₂ * y₁.im) * (γ₁ * z₂.im - γ₂ * z₁.im))
          = (d ^ 2 * (α₁ * y₂.im - α₂ * y₁.im) * m₂.U) *
            (CoordRing.normPoly x * (γ₁ * z₂.im - γ₂ * z₁.im) * m₁.U) := by ring
        _ = (CoordRing.normPoly x * m₁.U) * (d ^ 2 * m₂.U) := by rw [← hdet1, ← hdet2]
        _ = (CoordRing.normPoly x * d ^ 2 * m₁.U * m₂.U) * 1 := by ring
    exact mul_left_cancel₀ hnz hmul
  have hdetM_deg : (α₁ * y₂.im - α₂ * y₁.im).natDegree = 0 := by
    have hne1 : α₁ * y₂.im - α₂ * y₁.im ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod_one; exact zero_ne_one hprod_one
    have hne2 : γ₁ * z₂.im - γ₂ * z₁.im ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod_one; exact zero_ne_one hprod_one
    have hsum := congrArg Polynomial.natDegree hprod_one
    rw [Polynomial.natDegree_mul hne1 hne2, Polynomial.natDegree_one] at hsum
    omega
  -- Now `normPoly y₁ = det(M) * m₁.U * m₂.U` has degree `≤ 4`, forcing `y₁.im = 0`!
  have hy1_norm : CoordRing.normPoly y₁ = (α₁ * y₂.im - α₂ * y₁.im) * m₁.U * m₂.U := by
    have hn := congrArg CoordRing.normPoly hy₁_eq
    rw [CoordRing.normPoly_mul x, CoordRing.normPoly_mul (ofP d)] at hn
    have hn_u : CoordRing.normPoly (ofP m₁.U : CoordRing FCurve) = m₁.U ^ 2 := by
      simp [CoordRing.normPoly]
    have hn_d : CoordRing.normPoly (ofP d : CoordRing FCurve) = d ^ 2 := by
      simp [CoordRing.normPoly]
    rw [hn_u, hn_d] at hn
    have hmul : d ^ 2 * CoordRing.normPoly y₁ = d ^ 2 * ((α₁ * y₂.im - α₂ * y₁.im) * m₁.U * m₂.U) := by
      calc d ^ 2 * CoordRing.normPoly y₁
          = CoordRing.normPoly x * m₁.U ^ 2 := hn.symm
        _ = (CoordRing.normPoly x * m₁.U) * m₁.U := by ring
        _ = (d ^ 2 * (α₁ * y₂.im - α₂ * y₁.im) * m₂.U) * m₁.U := by rw [hdet1]
        _ = d ^ 2 * ((α₁ * y₂.im - α₂ * y₁.im) * m₁.U * m₂.U) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hd_ne) hmul
  have hy1_im : y₁.im = 0 := by
    by_contra him_ne
    have hdeg_rhs : (CoordRing.normPoly y₁).natDegree ≤ 4 := by
      rw [hy1_norm]
      calc ((α₁ * y₂.im - α₂ * y₁.im) * m₁.U * m₂.U).natDegree
          ≤ ((α₁ * y₂.im - α₂ * y₁.im) * m₁.U).natDegree + m₂.U.natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((α₁ * y₂.im - α₂ * y₁.im).natDegree + m₁.U.natDegree) + m₂.U.natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ 0 + 2 + 2 := by have := m₁.degU; have := m₂.degU; omega
    unfold CoordRing.normPoly at hdeg_rhs
    have hq2_ne : y₁.im ^ 2 ≠ 0 := pow_ne_zero 2 him_ne
    have hdeg_q : (y₁.im ^ 2 * FCurve).natDegree = 2 * y₁.im.natDegree + 5 := by
      rw [Polynomial.natDegree_mul hq2_ne FCurve_ne_zero, Polynomial.natDegree_pow, FCurve_natDegree]
    by_cases hp0 : y₁.re = 0
    · rw [hp0, zero_pow (by norm_num), zero_sub, Polynomial.natDegree_neg, hdeg_q] at hdeg_rhs
      omega
    · have hdeg_p : (y₁.re ^ 2).natDegree = 2 * y₁.re.natDegree := Polynomial.natDegree_pow _ 2
      have hne_deg : (y₁.re ^ 2).natDegree ≠ (y₁.im ^ 2 * FCurve).natDegree := by omega
      have hdeg_sub : (y₁.re ^ 2 - y₁.im ^ 2 * FCurve).natDegree =
          max (y₁.re ^ 2).natDegree (y₁.im ^ 2 * FCurve).natDegree := by
        rw [sub_eq_add_neg]
        rcases lt_or_gt_of_ne hne_deg with hlt | hgt
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rwa [Polynomial.natDegree_neg]),
            Polynomial.natDegree_neg, max_eq_right (le_of_lt hlt)]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_neg]),
            max_eq_left (le_of_lt hgt)]
      rw [hdeg_sub, hdeg_q] at hdeg_rhs
      have := le_max_right (y₁.re ^ 2).natDegree (2 * y₁.im.natDegree + 5)
      omega
  -- Since `y₁.im = 0`, we get `x.im = 0`, and then `d ∣ x.re` and `x.re ∣ d`!
  have hx_im : x.im = 0 := by
    have hi1 : x.im * m₁.U = d * y₁.im := by
      have := congrArg CoordRing.im hy₁_eq; simpa [ofP, CoordRing.ofPoly] using this
    rw [hy1_im, mul_zero] at hi1
    exact (mul_eq_zero.mp hi1).resolve_right m₁.monic.ne_zero
  have hx_re_ne : x.re ≠ 0 := fun h0 => hx_ne (CoordRing.ext h0 hx_im)
  have hd_dvd_x : d ∣ x.re := by
    have hi2 : x.re - x.im * m₁.V = d * y₂.im := by
      have := congrArg CoordRing.im hy₂_eq; simpa [sub_eq_add_neg] using this
    rw [hx_im, zero_mul, sub_zero] at hi2
    exact ⟨y₂.im, hi2⟩
  have hx_dvd_d : x.re ∣ d := by
    have hi4 : d = x.re * z₂.im + x.im * z₂.re := by
      have := congrArg CoordRing.im hz₂_eq; simpa using this
    rw [hx_im, zero_mul, add_zero] at hi4
    exact ⟨z₂.im, hi4⟩
  obtain ⟨u, hu⟩ := hd_dvd_x
  obtain ⟨v, hv⟩ := hx_dvd_d
  have huv : u * v = 1 := by
    have hmul : d * (u * v) = d * 1 := by calc d * (u * v) = (d * u) * v := by ring
      _ = x.re * v := by rw [← hu]
      _ = d := hv.symm
      _ = d * 1 := (mul_one d).symm
    exact mul_left_cancel₀ hd_ne hmul
  have hx_eq_ofPoly : x = ofP d * ofP u := by
    apply CoordRing.ext
    · simpa [ofP, CoordRing.ofPoly] using hu
    · simpa [ofP, CoordRing.ofPoly] using hx_im
  -- Cancel `d` and unit `u` to get `m₁.toIdeal = m₂.toIdeal`!
  have hIeq : m₁.toIdeal = m₂.toIdeal := by
    have h1 : ∀ z, z ∈ m₁.toIdeal → z ∈ m₂.toIdeal := by
      intro z hz
      have hmem : x * z ∈ Ideal.span {ofP d} * m₂.toIdeal := by
        rw [← hxd]; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hz
      obtain ⟨w, hw_mem, hw_eq⟩ := mem_span_singleton_mul_iff.mp hmem
      rw [hx_eq_ofPoly, mul_assoc] at hw_eq
      have hcancel : ofP u * z = w :=
        mul_left_cancel₀ ((ofPoly_eq_zero_iff d).not.mpr hd_ne) hw_eq
      have hz_eq : z = ofP v * w := by
        rw [← hcancel, ← mul_assoc, ← map_mul, mul_comm v u, huv, map_one, one_mul]
      rw [hz_eq]
      exact m₂.toIdeal.mul_mem_left _ hw_mem
    have h2 : ∀ z, z ∈ m₂.toIdeal → z ∈ m₁.toIdeal := by
      intro z hz
      have hmem : ofP d * z ∈ Ideal.span {x} * m₁.toIdeal := by
        rw [hxd]; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hz
      obtain ⟨w, hw_mem, hw_eq⟩ := mem_span_singleton_mul_iff.mp hmem
      rw [hx_eq_ofPoly, mul_assoc] at hw_eq
      have hcancel : z = ofP u * w :=
        mul_left_cancel₀ ((ofPoly_eq_zero_iff d).not.mpr hd_ne) hw_eq
      rw [hcancel]
      exact m₁.toIdeal.mul_mem_left _ hw_mem
    ext z; exact ⟨h1 z, h2 z⟩
  -- Deduce `m₁.U = m₂.U` and `m₁.V = m₂.V`!
  have hU12 : m₂.U ∣ m₁.U := by
    have hmem : ofP m₁.U ∈ m₂.toIdeal := hIeq ▸ Ideal.subset_span (Or.inl rfl)
    have := (mem_toIdeal_iff m₂ _).mp hmem
    simpa [ofP, CoordRing.ofPoly] using this
  have hU21 : m₁.U ∣ m₂.U := by
    have hmem : ofP m₂.U ∈ m₁.toIdeal := hIeq.symm ▸ Ideal.subset_span (Or.inl rfl)
    have := (mem_toIdeal_iff m₁ _).mp hmem
    simpa [ofP, CoordRing.ofPoly] using this
  have hUeq : m₁.U = m₂.U := by
    obtain ⟨q, hq⟩ := hU21
    obtain ⟨r, hr⟩ := hU12
    have hqr : q * r = 1 := by
      have hmul : m₁.U * (q * r) = m₁.U * 1 := by
        calc m₁.U * (q * r) = (m₁.U * q) * r := by ring
          _ = m₂.U * r := by rw [← hq]
          _ = m₁.U := hr.symm
          _ = m₁.U * 1 := (mul_one _).symm
      exact mul_left_cancel₀ m₁.monic.ne_zero hmul
    have hq_ne : q ≠ 0 := fun h0 => by rw [h0, zero_mul] at hqr; exact zero_ne_one hqr
    have hr_ne : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hqr; exact zero_ne_one hqr
    have hq_deg : q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hqr
      rw [Polynomial.natDegree_mul hq_ne hr_ne, Polynomial.natDegree_one] at hd; omega
    have hq_C : q = Polynomial.C (q.coeff 0) := eq_const_of_deg_lt_one (Or.inr (by omega))
    have hlc : m₂.U.leadingCoeff = m₁.U.leadingCoeff * q.leadingCoeff := by
      rw [hq, Polynomial.leadingCoeff_mul]
    rw [m₁.monic.leadingCoeff, m₂.monic.leadingCoeff, one_mul] at hlc
    have hq1 : q = 1 := by
      have hq0 : q.coeff 0 = 1 := by
        rw [← hq_deg]
        exact hlc.symm
      rw [hq_C, hq0, map_one]
    rw [hq, hq1, mul_one]
  have hVdvd : m₁.U ∣ m₂.V - m₁.V := by
    have hmem : wGen - ofP m₁.V ∈ m₂.toIdeal :=
      hIeq ▸ Ideal.subset_span (Or.inr rfl)
    have hd := (mem_toIdeal_iff m₂ _).mp hmem
    rw [← hUeq] at hd
    have heq : (wGen - ofP m₁.V : CoordRing FCurve).re +
        (wGen - ofP m₁.V : CoordRing FCurve).im * m₂.V = m₂.V - m₁.V := by
      simp [wGen, ofP, CoordRing.genW, CoordRing.ofPoly]; ring
    rwa [heq] at hd
  have hVeq : m₁.V = m₂.V := by
    by_contra hne
    have hsub_ne : m₂.V - m₁.V ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hle := Polynomial.natDegree_le_of_dvd hVdvd hsub_ne
    have hlt1 : m₁.V = 0 ∨ m₁.V.natDegree < m₁.U.natDegree := m₁.degV
    have hlt2 : m₂.V = 0 ∨ m₂.V.natDegree < m₁.U.natDegree := hUeq ▸ m₂.degV
    rcases hlt1 with h1 | h1 <;> rcases hlt2 with h2 | h2
    · exact hsub_ne (by rw [h1, h2, sub_self])
    · rw [h1, sub_zero] at hle; omega
    · rw [h2, zero_sub, Polynomial.natDegree_neg] at hle; omega
    · have hmax : (m₂.V - m₁.V).natDegree ≤ max m₂.V.natDegree m₁.V.natDegree :=
        Polynomial.natDegree_sub_le m₂.V m₁.V
      omega
  exact mumford_ext hUeq hVeq

/-- Coprime ideal composition lemma (Lemma A). -/
lemma ideal_mul_of_coprime {U₁ V₁ U₂ V₂ V : Polynomial ℚ}
    (hcop : IsCoprime U₁ U₂)
    (h1 : U₁ ∣ FCurve - V₁ ^ 2) (h2 : U₂ ∣ FCurve - V₂ ^ 2)
    (hv1 : U₁ ∣ V - V₁) (hv2 : U₂ ∣ V - V₂) :
    Ideal.span ({ofP U₁, wGen - ofP V₁} : Set (CoordRing FCurve)) *
      Ideal.span ({ofP U₂, wGen - ofP V₂} : Set (CoordRing FCurve)) =
      Ideal.span ({ofP (U₁ * U₂), wGen - ofP V} : Set (CoordRing FCurve)) := by
  have hdvdV : U₁ * U₂ ∣ FCurve - V ^ 2 := by
    have hd1 : U₁ ∣ FCurve - V ^ 2 := by
      have heq : FCurve - V ^ 2 = (FCurve - V₁ ^ 2) - (V - V₁) * (V + V₁) := by ring
      rw [heq]; exact dvd_sub h1 (dvd_mul_of_dvd_left hv1 _)
    have hd2 : U₂ ∣ FCurve - V ^ 2 := by
      have heq : FCurve - V ^ 2 = (FCurve - V₂ ^ 2) - (V - V₂) * (V + V₂) := by ring
      rw [heq]; exact dvd_sub h2 (dvd_mul_of_dvd_left hv2 _)
    exact hcop.mul_dvd hd1 hd2
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [mem_span_pair_iff h1] at hx
    rw [mem_span_pair_iff h2] at hy
    rw [mem_span_pair_iff hdvdV]
    have hcomb : (x * y).re + (x * y).im * V =
        (x.re + x.im * V) * (y.re + y.im * V) + x.im * y.im * (FCurve - V ^ 2) := by
      simp only [CoordRing.mul_re, CoordRing.mul_im]; ring
    rw [hcomb]
    have hx' : U₁ ∣ x.re + x.im * V := by
      have heq : x.re + x.im * V = (x.re + x.im * V₁) + x.im * (V - V₁) := by ring
      rw [heq]; exact dvd_add hx (dvd_mul_of_dvd_right hv1 _)
    have hy' : U₂ ∣ y.re + y.im * V := by
      have heq : y.re + y.im * V = (y.re + y.im * V₂) + y.im * (V - V₂) := by ring
      rw [heq]; exact dvd_add hy (dvd_mul_of_dvd_right hv2 _)
    exact dvd_add (mul_dvd_mul hx' hy') (dvd_mul_of_dvd_right hdvdV _)
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
    · obtain ⟨s, t, hst⟩ := hcop
      obtain ⟨q₁, hq₁⟩ := hv1
      obtain ⟨q₂, hq₂⟩ := hv2
      have h1_mem : ofP U₁ * (wGen - ofP V) ∈
          Ideal.span ({ofP U₁, wGen - ofP V₁} : Set (CoordRing FCurve)) *
          Ideal.span ({ofP U₂, wGen - ofP V₂} : Set (CoordRing FCurve)) := by
        have heq : ofP U₁ * (wGen - ofP V) =
            ofP U₁ * (wGen - ofP V₂) -
            ofP q₂ * (ofP U₁ * ofP U₂) := by
          have hv : V = V₂ + U₂ * q₂ := by linear_combination hq₂
          rw [hv, map_add, map_mul]; ring
        rw [heq]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl)))
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))))
      have h2_mem : ofP U₂ * (wGen - ofP V) ∈
          Ideal.span ({ofP U₁, wGen - ofP V₁} : Set (CoordRing FCurve)) *
          Ideal.span ({ofP U₂, wGen - ofP V₂} : Set (CoordRing FCurve)) := by
        have heq : ofP U₂ * (wGen - ofP V) =
            (wGen - ofP V₁) * ofP U₂ -
            ofP q₁ * (ofP U₁ * ofP U₂) := by
          have hv : V = V₁ + U₁ * q₁ := by linear_combination hq₁
          rw [hv, map_add, map_mul]; ring
        rw [heq]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inl rfl)))
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))))
      have hcomb : wGen - ofP V =
          ofP s * (ofP U₁ * (wGen - ofP V)) +
          ofP t * (ofP U₂ * (wGen - ofP V)) := by
        have h1 : (ofP (s * U₁ + t * U₂) : CoordRing FCurve) = 1 := by
          rw [hst, map_one]
        calc wGen - ofP V
            = 1 * (wGen - ofP V) := (one_mul _).symm
          _ = ofP (s * U₁ + t * U₂) * (wGen - ofP V) := by rw [h1]
          _ = _ := by rw [map_add, map_mul, map_mul]; ring
      rw [hcomb]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1_mem) (Ideal.mul_mem_left _ _ h2_mem)

/-- Coprime ideal squaring lemma (Lemma B). -/
lemma ideal_sq_of_coprime {U V W : Polynomial ℚ}
    (hcop : IsCoprime U V)
    (h1 : U ∣ FCurve - V ^ 2) (hw : U ∣ W - V) (hw2 : U ^ 2 ∣ FCurve - W ^ 2) :
    Ideal.span ({ofP U, wGen - ofP V} : Set (CoordRing FCurve)) ^ 2 =
      Ideal.span ({ofP (U ^ 2), wGen - ofP W} : Set (CoordRing FCurve)) := by
  rw [sq]
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [mem_span_pair_iff h1] at hx hy
    rw [mem_span_pair_iff hw2]
    have hcomb : (x * y).re + (x * y).im * W =
        (x.re + x.im * W) * (y.re + y.im * W) + x.im * y.im * (FCurve - W ^ 2) := by
      simp only [CoordRing.mul_re, CoordRing.mul_im]; ring
    rw [hcomb]
    have hx' : U ∣ x.re + x.im * W := by
      have heq : x.re + x.im * W = (x.re + x.im * V) + x.im * (W - V) := by ring
      rw [heq]; exact dvd_add hx (dvd_mul_of_dvd_right hw _)
    have hy' : U ∣ y.re + y.im * W := by
      have heq : y.re + y.im * W = (y.re + y.im * V) + y.im * (W - V) := by ring
      rw [heq]; exact dvd_add hy (dvd_mul_of_dvd_right hw _)
    have hprod : U ^ 2 ∣ (x.re + x.im * W) * (y.re + y.im * W) := by
      rw [sq]; exact mul_dvd_mul hx' hy'
    exact dvd_add hprod (dvd_mul_of_dvd_right hw2 _)
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · rw [sq, map_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
    · obtain ⟨q, hq⟩ := hw
      obtain ⟨q2, hq2⟩ := hw2
      set I := Ideal.span ({ofP U, wGen - ofP V} : Set (CoordRing FCurve))
      have hU2_mem : ofP (U ^ 2) ∈ I * I := by
        rw [sq, map_mul]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
      have hUW_mem : ofP U * (wGen - ofP W) ∈ I * I := by
        have heq : ofP U * (wGen - ofP W) =
            ofP U * (wGen - ofP V) -
            ofP q * ofP (U ^ 2) := by
          have hv : W = V + U * q := by linear_combination hq
          rw [hv, sq, map_add, map_mul, map_mul]; ring
        rw [heq]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl)))
          (Ideal.mul_mem_left _ _ hU2_mem)
      have h2VW_mem : ofP (2 * V) * (wGen - ofP W) ∈ I * I := by
        have hsq_mem : (wGen - ofP V) * (wGen - ofP V) ∈ I * I :=
          Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl))
        have heq : ofP (2 * V) * (wGen - ofP W) =
            ofP q2 * ofP (U ^ 2) +
            ofP (q ^ 2) * ofP (U ^ 2) -
            (wGen - ofP V) * (wGen - ofP V) := by
          have hW : W = V + U * q := by linear_combination hq
          have hF : FCurve = W ^ 2 + U ^ 2 * q2 := by linear_combination hq2
          apply CoordRing.ext
          · simp only [CoordRing.sub_re, CoordRing.add_re, CoordRing.mul_re, CoordRing.sub_im,
              ofPoly_re_eq, ofPoly_im_eq, genW_re_eq, genW_im_eq]
            linear_combination hF + (W - V + U * q) * hW
          · simp only [CoordRing.sub_im, CoordRing.add_im, CoordRing.mul_im, CoordRing.sub_re,
              ofPoly_re_eq, ofPoly_im_eq, genW_re_eq, genW_im_eq]
            ring
        rw [heq]
        exact Ideal.sub_mem _
          (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hU2_mem) (Ideal.mul_mem_left _ _ hU2_mem))
          hsq_mem
      have hcop2 : IsCoprime U (2 * V) := by
        obtain ⟨s, t, hst⟩ := hcop
        refine ⟨s, Polynomial.C (1 / 2 : ℚ) * t, ?_⟩
        have h2 : (2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
          have hc2 : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
          rw [hc2, ← map_mul]; norm_num
        calc s * U + Polynomial.C (1 / 2 : ℚ) * t * (2 * V)
            = s * U + (2 * Polynomial.C (1 / 2 : ℚ)) * (t * V) := by ring
          _ = s * U + t * V := by rw [h2, one_mul]
          _ = 1 := hst
      obtain ⟨s, t, hst⟩ := hcop2
      have hcomb : wGen - ofP W =
          ofP s * (ofP U * (wGen - ofP W)) +
          ofP t * (ofP (2 * V) * (wGen - ofP W)) := by
        have h1' : (ofP (s * U + t * (2 * V)) : CoordRing FCurve) = 1 := by
          rw [hst, map_one]
        calc wGen - ofP W
            = 1 * (wGen - ofP W) := (one_mul _).symm
          _ = ofP (s * U + t * (2 * V)) * (wGen - ofP W) := by rw [h1']
          _ = _ := by rw [map_add, map_mul, map_mul]; ring
      rw [hcomb]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hUW_mem) (Ideal.mul_mem_left _ _ h2VW_mem)

/-- One-step Cantor ideal reduction lemma (Lemma C). -/
lemma idealEquiv_reduce_step {U W U' V' : Polynomial ℚ} {c : ℚ}
    (hc : c ≠ 0) (hU' : U' ≠ 0)
    (hfac : FCurve - W ^ 2 = Polynomial.C c * U * U')
    (hV' : U' ∣ V' + W) :
    IdealEquiv
      (Ideal.span ({ofP U, wGen - ofP W} : Set (CoordRing FCurve)))
      (Ideal.span ({ofP U', wGen - ofP V'} : Set (CoordRing FCurve))) := by
  have hw_ne : (wGen - ofP W : CoordRing FCurve) ≠ 0 := by
    intro h0
    have := congrArg CoordRing.im h0
    simp [wGen, ofP, CoordRing.genW, CoordRing.ofPoly] at this
  have hU'_ne : (ofP U' : CoordRing FCurve) ≠ 0 :=
    (ofPoly_eq_zero_iff U').not.mpr hU'
  refine ⟨ofP U', wGen - ofP W, hU'_ne, hw_ne, ?_⟩
  have hspan_eq :
      Ideal.span ({ofP U', wGen - ofP V'} : Set (CoordRing FCurve)) =
      Ideal.span ({ofP U', wGen + ofP W} : Set (CoordRing FCurve)) := by
    obtain ⟨q, hq⟩ := hV'
    have hV'eq : V' = -W + U' * q := by linear_combination hq
    apply le_antisymm <;> rw [Ideal.span_le] <;> intro z hz <;> rcases hz with rfl | rfl
    · exact Ideal.subset_span (Or.inl rfl)
    · have heq : wGen - ofP V' =
          (wGen + ofP W) - ofP q * ofP U' := by
        rw [hV'eq, map_add, map_neg, map_mul]; ring
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.subset_span (Or.inr rfl))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    · exact Ideal.subset_span (Or.inl rfl)
    · have heq : wGen + ofP W =
          (wGen - ofP V') + ofP q * ofP U' := by
        rw [hV'eq, map_add, map_neg, map_mul]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.subset_span (Or.inr rfl))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
  rw [hspan_eq]
  -- Expand both products of principal * 2-generated ideals!
  have hmul_pair : ∀ (x y z : CoordRing FCurve),
      Ideal.span {x} * Ideal.span ({y, z} : Set (CoordRing FCurve)) =
      Ideal.span ({x * y, x * z} : Set (CoordRing FCurve)) := by
    intro x y z
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro a ha b hb
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨r, rfl⟩ := ha
      rw [Ideal.mem_span_pair] at hb
      obtain ⟨s, t, rfl⟩ := hb
      have heq : (x * r) * (s * y + t * z) = (r * s) * (x * y) + (r * t) * (x * z) := by ring
      rw [heq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
    · rw [Ideal.span_le]
      intro a ha
      rcases ha with rfl | rfl
      · exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (Or.inl rfl))
      · exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span (Or.inr rfl))
  rw [hmul_pair, hmul_pair]
  have hprod_w : (wGen - ofP W : CoordRing FCurve) *
      (wGen + ofP W) =
      ofP (Polynomial.C c) * (ofP U' * ofP U) := by
    have h1 : (wGen - ofP W : CoordRing FCurve) *
        (wGen + ofP W) = ofP (FCurve - W ^ 2) := by
      calc (wGen - ofP W : CoordRing FCurve) * (wGen + ofP W)
          = wGen ^ 2 - ofP W ^ 2 := by ring
        _ = ofP FCurve - ofP (W ^ 2) := by rw [CoordRing.genW_sq, ← map_pow]
        _ = ofP (FCurve - W ^ 2) := (map_sub _ _ _).symm
    rw [h1, hfac, map_mul, map_mul]; ring
  have hc_inv : (ofP (Polynomial.C c⁻¹) : CoordRing FCurve) *
      ofP (Polynomial.C c) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
  apply le_antisymm <;> rw [Ideal.span_le] <;> intro a ha <;> rcases ha with rfl | rfl
  · have heq : ofP U' * ofP U =
        ofP (Polynomial.C c⁻¹) *
        ((wGen - ofP W) * (wGen + ofP W)) := by
      rw [hprod_w, ← mul_assoc, hc_inv, one_mul]
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
  · exact Ideal.subset_span (Or.inl (mul_comm _ _))
  · exact Ideal.subset_span (Or.inr (mul_comm _ _))
  · rw [hprod_w]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))

lemma T_ideal_sq : T_ideal * T_ideal = Ideal.span {ofP Polynomial.X} := by
  unfold T_ideal pointIdeal
  have hT_eq : Ideal.span ({CoordRing.ofPoly (Polynomial.X - Polynomial.C (0 : ℚ)),
      CoordRing.genW - CoordRing.ofPoly (Polynomial.C (0 : ℚ))} : Set (CoordRing FCurve)) =
      Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) := by
    simp only [map_zero, sub_zero]
  rw [hT_eq]
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    have hdX : Polynomial.X ∣ FCurve - (0 : Polynomial ℚ) ^ 2 := by
      rw [zero_pow (by norm_num), sub_zero]; exact dvd_mul_right _ _
    rw [mem_span_pair_iff hdX] at hx hy
    rw [Ideal.mem_span_singleton]
    simp only [mul_zero, add_zero] at hx hy
    obtain ⟨px, hpx⟩ := hx
    obtain ⟨py, hpy⟩ := hy
    refine ⟨⟨Polynomial.X * px * py + x.im * y.im * qU, px * y.im + x.im * py⟩, ?_⟩
    apply CoordRing.ext
    · simp only [CoordRing.mul_re, ofPoly_re_eq, ofPoly_im_eq, hpx, hpy]
      have hF : FCurve = Polynomial.X * qU := rfl
      linear_combination (x.im * y.im) * hF
    · simp only [CoordRing.mul_im, ofPoly_re_eq, ofPoly_im_eq, hpx, hpy]
      ring
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl
    have hX2 : ofP (Polynomial.X ^ 2) ∈
        Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) *
        Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) := by
      rw [sq, map_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
    have hF : ofP FCurve ∈
        Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) *
        Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) := by
      have h : (ofP FCurve : CoordRing FCurve) = (wGen - ofP 0) * (wGen - ofP 0) := by
        simp only [map_zero, sub_zero, ← sq, CoordRing.genW_sq]
      rw [h]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inr rfl))
    let R : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.C 16 * Polynomial.X ^ 2 +
      Polynomial.C (-48 : ℚ) * Polynomial.X + Polynomial.C 48
    have hbez : ofP Polynomial.X =
        ofP (Polynomial.C (-1 / 16 : ℚ)) *
          (ofP FCurve - ofP R * ofP (Polynomial.X ^ 2)) := by
      rw [← map_mul, ← map_sub, ← map_mul]
      congr 1
      have h1 : FCurve - R * Polynomial.X ^ 2 = Polynomial.C (-16 : ℚ) * Polynomial.X := by
        simp only [FCurve, qU, R, map_neg, map_ofNat]; ring
      rw [h1, ← mul_assoc, ← map_mul]
      norm_num
    have hmem : ofP (Polynomial.C (-1 / 16 : ℚ)) * (ofP FCurve - ofP R * ofP (Polynomial.X ^ 2)) ∈
        Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) *
        Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) :=
      Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hF (Ideal.mul_mem_left _ _ hX2))
    rwa [← hbez] at hmem

lemma P2_ideal_mul_negP2 :
    P2_ideal * negP2_ideal = Ideal.span {ofP (Polynomial.X - Polynomial.C 2)} := by
  unfold P2_ideal negP2_ideal pointIdeal
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    have hd1 : Polynomial.X - Polynomial.C 2 ∣ FCurve - (Polynomial.C (8 : ℚ)) ^ 2 := by
      refine ⟨Polynomial.X ^ 4 + Polynomial.C 18 * Polynomial.X ^ 3 +
        Polynomial.C (-12 : ℚ) * Polynomial.X ^ 2 + Polynomial.C 24 * Polynomial.X + Polynomial.C 32, ?_⟩
      simp only [FCurve, qU, map_neg, map_ofNat]; ring
    have hd2 : Polynomial.X - Polynomial.C 2 ∣ FCurve - (Polynomial.C (-8 : ℚ)) ^ 2 := by
      refine ⟨Polynomial.X ^ 4 + Polynomial.C 18 * Polynomial.X ^ 3 +
        Polynomial.C (-12 : ℚ) * Polynomial.X ^ 2 + Polynomial.C 24 * Polynomial.X + Polynomial.C 32, ?_⟩
      simp only [FCurve, qU, map_neg, map_ofNat]; ring
    rw [mem_span_pair_iff hd1] at hx
    rw [mem_span_pair_iff hd2] at hy
    rw [Ideal.mem_span_singleton]
    obtain ⟨px, hpx⟩ := hx
    obtain ⟨py, hpy⟩ := hy
    obtain ⟨Q2, hQ2⟩ := hd1
    refine ⟨⟨(Polynomial.X - Polynomial.C 2) * px * py + Polynomial.C 8 * (px * y.im - py * x.im) + x.im * y.im * Q2,
      px * y.im + py * x.im⟩, ?_⟩
    apply CoordRing.ext
    · simp only [CoordRing.mul_re, ofPoly_re_eq, ofPoly_im_eq]
      have hxre : x.re = (Polynomial.X - Polynomial.C 2) * px - x.im * Polynomial.C 8 := by linear_combination hpx
      have hyre : y.re = (Polynomial.X - Polynomial.C 2) * py + y.im * Polynomial.C 8 := by
        rw [map_neg] at hpy; linear_combination hpy
      have hF : FCurve - (Polynomial.C (8 : ℚ)) ^ 2 = (Polynomial.X - Polynomial.C 2) * Q2 := hQ2
      rw [hxre, hyre]
      linear_combination (x.im * y.im) * hF
    · simp only [CoordRing.mul_im, ofPoly_re_eq, ofPoly_im_eq]
      have hxre : x.re = (Polynomial.X - Polynomial.C 2) * px - x.im * Polynomial.C 8 := by linear_combination hpx
      have hyre : y.re = (Polynomial.X - Polynomial.C 2) * py + y.im * Polynomial.C 8 := by
        rw [map_neg] at hpy; linear_combination hpy
      rw [hxre, hyre]; ring
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl
    have hm1 : ofP (Polynomial.X - Polynomial.C 2) * (wGen - ofP (Polynomial.C (-8))) ∈
        Ideal.span ({ofP (Polynomial.X - Polynomial.C 2), wGen - ofP (Polynomial.C 8)} : Set (CoordRing FCurve)) *
        Ideal.span ({ofP (Polynomial.X - Polynomial.C 2), wGen - ofP (Polynomial.C (-8))} : Set (CoordRing FCurve)) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))
    have hm2 : (wGen - ofP (Polynomial.C 8)) * ofP (Polynomial.X - Polynomial.C 2) ∈
        Ideal.span ({ofP (Polynomial.X - Polynomial.C 2), wGen - ofP (Polynomial.C 8)} : Set (CoordRing FCurve)) *
        Ideal.span ({ofP (Polynomial.X - Polynomial.C 2), wGen - ofP (Polynomial.C (-8))} : Set (CoordRing FCurve)) :=
      Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inl rfl))
    have heq : ofP (Polynomial.X - Polynomial.C 2) =
        ofP (Polynomial.C (1 / 16 : ℚ)) *
          (ofP (Polynomial.X - Polynomial.C 2) * (wGen - ofP (Polynomial.C (-8))) -
          (wGen - ofP (Polynomial.C 8)) * ofP (Polynomial.X - Polynomial.C 2)) := by
      have hdiff : ofP (Polynomial.X - Polynomial.C 2) * (wGen - ofP (Polynomial.C (-8))) -
          (wGen - ofP (Polynomial.C 8)) * ofP (Polynomial.X - Polynomial.C 2) =
          ofP (Polynomial.C (16 : ℚ) * (Polynomial.X - Polynomial.C 2)) := by
        apply CoordRing.ext
        · simp only [CoordRing.sub_re, CoordRing.mul_re, ofPoly_re_eq, ofPoly_im_eq, genW_re_eq]
          simp only [map_neg, map_ofNat]
          ring
        · simp only [CoordRing.sub_im, CoordRing.mul_im, ofPoly_re_eq, ofPoly_im_eq, genW_im_eq]
          ring
      rw [hdiff, ← map_mul, ← mul_assoc, ← map_mul]
      norm_num
    have hmem : ofP (Polynomial.C (1 / 16 : ℚ)) *
          (ofP (Polynomial.X - Polynomial.C 2) * (wGen - ofP (Polynomial.C (-8))) -
          (wGen - ofP (Polynomial.C 8)) * ofP (Polynomial.X - Polynomial.C 2)) ∈
        Ideal.span ({ofP (Polynomial.X - Polynomial.C 2), wGen - ofP (Polynomial.C 8)} : Set (CoordRing FCurve)) *
        Ideal.span ({ofP (Polynomial.X - Polynomial.C 2), wGen - ofP (Polynomial.C (-8))} : Set (CoordRing FCurve)) :=
      Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hm1 hm2)
    rwa [← heq] at hmem

lemma ideal_mul_conj_of_coprime {U V : Polynomial ℚ}
    (hcop : IsCoprime U V) (hdvd : U ∣ FCurve - V ^ 2) :
    Ideal.span ({ofP U, wGen - ofP V} : Set (CoordRing FCurve)) *
      Ideal.span ({ofP U, wGen - ofP (-V)} : Set (CoordRing FCurve)) =
      Ideal.span {ofP U} := by
  have hdvd' : U ∣ FCurve - (-V) ^ 2 := by simpa using hdvd
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [mem_span_pair_iff hdvd] at hx
    rw [mem_span_pair_iff hdvd'] at hy
    rw [Ideal.mem_span_singleton]
    obtain ⟨px, hpx⟩ := hx
    obtain ⟨py, hpy⟩ := hy
    obtain ⟨Q, hQ⟩ := hdvd
    refine ⟨⟨U * px * py + V * (px * y.im - py * x.im) + x.im * y.im * Q, px * y.im + py * x.im⟩, ?_⟩
    apply CoordRing.ext
    · simp only [CoordRing.mul_re, ofPoly_re_eq, ofPoly_im_eq]
      have hxre : x.re = U * px - x.im * V := by linear_combination hpx
      have hyre : y.re = U * py + y.im * V := by linear_combination hpy
      rw [hxre, hyre]
      linear_combination (x.im * y.im) * hQ
    · simp only [CoordRing.mul_im, ofPoly_re_eq, ofPoly_im_eq]
      have hxre : x.re = U * px - x.im * V := by linear_combination hpx
      have hyre : y.re = U * py + y.im * V := by linear_combination hpy
      rw [hxre, hyre]; ring
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl
    set I := Ideal.span ({ofP U, wGen - ofP V} : Set (CoordRing FCurve))
    set J := Ideal.span ({ofP U, wGen - ofP (-V)} : Set (CoordRing FCurve))
    have hU2 : ofP (U * U) ∈ I * J := by
      rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inl rfl))
    have h2UV : ofP (U * (2 * V)) ∈ I * J := by
      have hm1 : ofP U * (wGen - ofP (-V)) ∈ I * J :=
        Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))
      have hm2 : (wGen - ofP V) * ofP U ∈ I * J :=
        Ideal.mul_mem_mul (Ideal.subset_span (Or.inr rfl)) (Ideal.subset_span (Or.inl rfl))
      have heq : ofP (U * (2 * V)) =
          ofP U * (wGen - ofP (-V)) - (wGen - ofP V) * ofP U := by
        apply CoordRing.ext
        · simp; ring
        · simp
      rw [heq]
      exact Ideal.sub_mem _ hm1 hm2
    obtain ⟨s, t, hst⟩ := hcop
    have heq : ofP U =
        ofP s * ofP (U * U) +
        ofP (Polynomial.C (1 / 2 : ℚ) * t) * ofP (U * (2 * V)) := by
      rw [← map_mul, ← map_mul, ← map_add]
      congr 1
      have h2 : Polynomial.C (1 / 2 : ℚ) * (2 : Polynomial ℚ) = 1 := by
        have hc2 : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
        rw [hc2, ← map_mul]; norm_num
      calc U = (s * U + t * V) * U := by rw [hst, one_mul]
        _ = s * (U * U) + (Polynomial.C (1 / 2 : ℚ) * 2) * (t * V * U) := by rw [h2, one_mul]; ring
        _ = s * (U * U) + Polynomial.C (1 / 2 : ℚ) * t * (U * (2 * V)) := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hU2) (Ideal.mul_mem_left _ _ h2UV)

/-- Opposite Mumford pair `(m.U, -m.V)`. -/
noncomputable def negMumford (m : Mumford FCurve) : Mumford FCurve where
  U := m.U
  V := -m.V
  monic := m.monic
  degU := m.degU
  degV := by
    rcases m.degV with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simpa using h)
  dvd := by simpa using m.dvd

lemma kummerCoords_negMumford (m : Mumford FCurve) :
    kummerCoords (negMumford m) = kummerCoords m := by
  unfold kummerCoords negMumford
  simp only [Polynomial.coeff_neg, neg_sq]

lemma idealEquiv_mul_negMumford (m : Mumford FCurve) :
    IdealEquiv (m.toIdeal * (negMumford m).toIdeal) ⊤ := by
  by_cases h0 : m.U.natDegree = 0
  · have hU : m.U = 1 := eq_one_of_monic_deg_zero m.monic h0
    have hV : m.V = 0 := by rcases m.degV with hv | hv; exact hv; omega
    have htop : m.toIdeal = ⊤ := by
      rw [Ideal.eq_top_iff_one]; unfold Mumford.toIdeal; rw [hU, map_one]; exact Ideal.subset_span (Or.inl rfl)
    have htop2 : (negMumford m).toIdeal = ⊤ := by
      rw [Ideal.eq_top_iff_one]; unfold Mumford.toIdeal negMumford; dsimp; rw [hU, map_one]; exact Ideal.subset_span (Or.inl rfl)
    rw [htop, htop2, Ideal.mul_top]; exact idealEquiv_refl ⊤
  · by_cases h1 : m.U.natDegree = 1
    · set c := -m.U.coeff 0
      have hU : m.U = Polynomial.X - Polynomial.C c := eq_linear_of_monic_deg_one m.monic h1
      have hV : m.V = Polynomial.C (m.V.coeff 0) :=
        eq_const_of_deg_lt_one (by rcases m.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
      by_cases hc0 : c = 0
      · have hUX : m.U = Polynomial.X := by rw [hU, hc0, map_zero, sub_zero]
        have hv0 : m.V.coeff 0 = 0 := by
          obtain ⟨q, hq⟩ := m.dvd
          have hev := congrArg (Polynomial.eval 0) hq
          rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV, Polynomial.eval_C,
            hUX, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
          unfold FEval at hev; nlinarith
        have hV0 : m.V = 0 := by rw [hV, hv0, map_zero]
        have hmT : m.toIdeal = T_ideal := by
          unfold Mumford.toIdeal T_ideal pointIdeal; rw [hUX, hV0]; simp
        have hnmT : (negMumford m).toIdeal = T_ideal := by
          unfold Mumford.toIdeal negMumford T_ideal pointIdeal; dsimp; rw [hUX, hV0]; simp
        rw [hmT, hnmT, T_ideal_sq]
        exact ⟨1, ofP Polynomial.X, one_ne_zero,
          (ofPoly_eq_zero_iff Polynomial.X).not.mpr Polynomial.X_ne_zero, by simp⟩
      · have hy_ne : m.V.coeff 0 ≠ 0 := by
          intro hv0
          obtain ⟨q, hq⟩ := m.dvd
          have hev := congrArg (Polynomial.eval c) hq
          rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV, hv0, map_zero,
            Polynomial.eval_zero, hU, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hev
          have hFc : FEval c = 0 := by linarith
          exact hc0 ((FEval_eq_zero_iff c).mp hFc)
        have hcop : IsCoprime m.U m.V := by
          set y := m.V.coeff 0
          refine ⟨0, Polynomial.C (y⁻¹), ?_⟩
          rw [zero_mul, zero_add, hV, ← map_mul, inv_mul_cancel₀ hy_ne, map_one]
        have hmul := ideal_mul_conj_of_coprime hcop m.dvd
        change m.toIdeal * (negMumford m).toIdeal = Ideal.span {ofP m.U} at hmul
        rw [hmul]
        exact ⟨1, ofP m.U, one_ne_zero,
          (ofPoly_eq_zero_iff m.U).not.mpr m.monic.ne_zero, by simp⟩
    · have h2 : m.U.natDegree = 2 := by have := m.degU; omega
      by_cases hs2 : m.U.coeff 0 = 0
      · set s₁ := -m.U.coeff 1
        have hU : m.U = Polynomial.X * (Polynomial.X - Polynomial.C s₁) := by
          rw [eq_quadratic_of_monic_deg_two m.monic h2, hs2, map_zero, add_zero]; ring
        have hV : m.V = Polynomial.C (m.V.coeff 1) * Polynomial.X + Polynomial.C (m.V.coeff 0) :=
          eq_linear_of_deg_lt_two (by rcases m.degV with hv | hv; exact Or.inl hv; exact Or.inr (by omega))
        obtain ⟨hA, hB⟩ := mumford_deg2_eqs m h2
        rw [hs2] at hB
        have hv0 : m.V.coeff 0 = 0 := by
          have : m.V.coeff 0 ^ 2 = 0 := by linarith
          exact mul_self_eq_zero.mp (by rwa [← sq])
        have hs1_ne : s₁ ≠ 0 := by
          intro hs10
          rw [hs2, hv0] at hA
          have hs1_eq : -m.U.coeff 1 = 0 := hs10
          rw [hs1_eq] at hA
          norm_num at hA
        have hcopX : IsCoprime Polynomial.X (Polynomial.X - Polynomial.C s₁) := by
          refine ⟨Polynomial.C (s₁⁻¹), Polynomial.C (-s₁⁻¹), ?_⟩
          have h1 : Polynomial.C (s₁⁻¹) * Polynomial.X + Polynomial.C (-s₁⁻¹) * (Polynomial.X - Polynomial.C s₁) =
              Polynomial.C (s₁⁻¹ * s₁) := by simp only [map_neg, map_mul]; ring
          rw [h1, inv_mul_cancel₀ hs1_ne, map_one]
        set v₁ := m.V.coeff 1
        have hV_lin : m.V = Polynomial.C v₁ * Polynomial.X := by
          rw [hV, hv0, map_zero, add_zero]
        have hFc : (v₁ * s₁) ^ 2 = FEval s₁ := by
          obtain ⟨q, hq⟩ := m.dvd
          have hev := congrArg (Polynomial.eval s₁) hq
          rw [Polynomial.eval_sub, eval_FCurve, Polynomial.eval_pow, hV_lin, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, hU, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_mul] at hev
          linarith
        have hy_ne : v₁ * s₁ ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num)] at hFc
          exact hs1_ne ((FEval_eq_zero_iff s₁).mp hFc.symm)
        have hd_c : Polynomial.X - Polynomial.C s₁ ∣ FCurve - (Polynomial.C (v₁ * s₁)) ^ 2 := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, eval_FCurve,
            Polynomial.eval_pow, Polynomial.eval_C, hFc, sub_self]
        have hd_X : Polynomial.X ∣ FCurve - (0 : Polynomial ℚ) ^ 2 := by
          rw [zero_pow (by norm_num), sub_zero]; exact dvd_mul_right _ _
        have hT_eq : T_ideal = Ideal.span ({ofP Polynomial.X, wGen - ofP 0} : Set (CoordRing FCurve)) := by
          unfold T_ideal pointIdeal; simp only [map_zero, sub_zero]
        have hm_fac : m.toIdeal = T_ideal * pointIdeal s₁ (v₁ * s₁) := by
          rw [hT_eq]
          unfold Mumford.toIdeal pointIdeal
          rw [hU]
          refine (ideal_mul_of_coprime hcopX hd_X hd_c ?_ ?_).symm
          · rw [hV_lin, sub_zero]; exact dvd_mul_left _ _
          · rw [hV_lin]; refine ⟨Polynomial.C v₁, ?_⟩; simp only [map_mul]; ring
        have hnm_fac : (negMumford m).toIdeal = T_ideal * pointIdeal s₁ (-(v₁ * s₁)) := by
          rw [hT_eq]
          unfold Mumford.toIdeal negMumford pointIdeal
          dsimp
          rw [hU]
          have hd_c' : Polynomial.X - Polynomial.C s₁ ∣ FCurve - (Polynomial.C (-(v₁ * s₁))) ^ 2 := by
            simpa [map_neg] using hd_c
          refine (ideal_mul_of_coprime hcopX hd_X hd_c' ?_ ?_).symm
          · rw [hV_lin, sub_zero]; refine ⟨-Polynomial.C v₁, ?_⟩; ring
          · rw [hV_lin]; refine ⟨-Polynomial.C v₁, ?_⟩; simp only [map_neg, map_mul]; ring
        have hcop_c : IsCoprime (Polynomial.X - Polynomial.C s₁) (Polynomial.C (v₁ * s₁)) := by
          refine ⟨0, Polynomial.C ((v₁ * s₁)⁻¹), ?_⟩
          rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hy_ne, map_one]
        have hmul_c : pointIdeal s₁ (v₁ * s₁) * pointIdeal s₁ (-(v₁ * s₁)) =
            Ideal.span {ofP (Polynomial.X - Polynomial.C s₁)} := by
          unfold pointIdeal
          simpa [map_neg] using ideal_mul_conj_of_coprime hcop_c hd_c
        rw [hm_fac, hnm_fac]
        have hprod : (T_ideal * pointIdeal s₁ (v₁ * s₁)) *
            (T_ideal * pointIdeal s₁ (-(v₁ * s₁))) =
            Ideal.span {ofP (Polynomial.X * (Polynomial.X - Polynomial.C s₁))} := by
          calc (T_ideal * pointIdeal s₁ (v₁ * s₁)) *
                (T_ideal * pointIdeal s₁ (-(v₁ * s₁)))
              = (T_ideal * T_ideal) * (pointIdeal s₁ (v₁ * s₁) * pointIdeal s₁ (-(v₁ * s₁))) := by ring
            _ = Ideal.span {ofP Polynomial.X} *
                Ideal.span {ofP (Polynomial.X - Polynomial.C s₁)} := by rw [T_ideal_sq, hmul_c]
            _ = Ideal.span {ofP (Polynomial.X * (Polynomial.X - Polynomial.C s₁))} := by
                rw [Ideal.span_singleton_mul_span_singleton, ← map_mul]
        rw [hprod, ← hU]
        exact ⟨1, ofP m.U, one_ne_zero,
          (ofPoly_eq_zero_iff m.U).not.mpr m.monic.ne_zero, by simp⟩
      · have hcop := isCoprime_of_mumford_deg2_s2_ne_zero m h2 hs2
        have hmul := ideal_mul_conj_of_coprime hcop m.dvd
        change m.toIdeal * (negMumford m).toIdeal = Ideal.span {ofP m.U} at hmul
        rw [hmul]
        exact ⟨1, ofP m.U, one_ne_zero,
          (ofPoly_eq_zero_iff m.U).not.mpr m.monic.ne_zero, by simp⟩

/-- Negation invariance of `kummerCoords`: opposite divisors have identical Kummer coordinates. -/
theorem kummerCoords_neg {m₁ m₂ : Mumford FCurve}
    (h : IdealEquiv (m₁.toIdeal * m₂.toIdeal) ⊤) :
    kummerCoords m₁ = kummerCoords m₂ := by
  have h1 : IdealEquiv (m₁.toIdeal * (negMumford m₁).toIdeal) ⊤ := idealEquiv_mul_negMumford m₁
  -- Multiply `m₁ * m₂ ~ ⊤` by `negMumford m₁` and use `m₁ * negMumford m₁ ~ ⊤`!
  have h2 : IdealEquiv (m₂.toIdeal) (negMumford m₁).toIdeal := by
    have ha : IdealEquiv ((m₁.toIdeal * (negMumford m₁).toIdeal) * m₂.toIdeal)
        (⊤ * m₂.toIdeal) := idealEquiv_mul h1 (idealEquiv_refl m₂.toIdeal)
    have hb : IdealEquiv ((m₁.toIdeal * m₂.toIdeal) * (negMumford m₁).toIdeal)
        (⊤ * (negMumford m₁).toIdeal) := idealEquiv_mul h (idealEquiv_refl (negMumford m₁).toIdeal)
    have hcomm : (m₁.toIdeal * (negMumford m₁).toIdeal) * m₂.toIdeal =
        (m₁.toIdeal * m₂.toIdeal) * (negMumford m₁).toIdeal := by ring
    rw [Ideal.top_mul] at ha hb
    rw [hcomm] at ha
    exact idealEquiv_trans (idealEquiv_symm ha) hb
  have heq : m₂ = negMumford m₁ := mumford_eq_of_idealEquiv h2
  rw [heq, kummerCoords_negMumford]


end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
