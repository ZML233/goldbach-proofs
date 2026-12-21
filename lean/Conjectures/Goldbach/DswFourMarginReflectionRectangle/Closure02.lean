import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01

/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT License (adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

set_option maxHeartbeats 2000000 in
section
open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open Cslib.NumberTheory

namespace OddTwin.Char3Prop26Closure
noncomputable section
variable {F : Type*} [Field F]

/-! ## Section 2: Auxiliary-Frequency Reflection Kernel & Unconditional Proof of Lemma 2.5(1) -/

section Lemma25WeakReflection

variable {F : Type*} [Field F]

/-- Auxiliary-frequency inner reflection sum including the infinite-place twist
`e_∞(T^{a - H} θ r / A) = residueChar F ψ A (X ^ (a - H) * θ * r)`. -/
def reflectionInnerAux [Fintype F] {a R₀ : ℕ} (H J : ℕ)
    (ψ : AddChar F ℂ) (Q : M F R₀) (w : F[X]) (θ : V F J) (α : M F a → ℂ) : ℂ :=
  ∑ A : M F a, if h : IsCoprime A.val Q.val then
    α A * ∑ r : V F H, if r = 0 then 0 else
      ψ (-(r.val.coeff (H - 1))) *
        residueChar F ψ Q.val (w * r.val * bezoutLeft h) *
        residueChar F ψ A.val (X ^ (a - H) * θ.val * r.val)
    else 0

/-- Full fourth-moment reflection kernel `𝒦_{a, H}^{(α)}(R₀, J)` from equation (2.15) of `main.tex`. -/
def reflectionKernel [Fintype F] {a R₀ : ℕ} (H J : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) : ℝ :=
  ((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀ + J))⁻¹ *
    ∑ θ : V F J, ∑ Q : M F R₀,
      ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
        ‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4

theorem reflectionKernel_nonneg [Fintype F] {a R₀ : ℕ} (H J : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) :
    0 ≤ reflectionKernel (R₀ := R₀) H J ψ α := by
  unfold reflectionKernel
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity)

/-- At `J = 0`, `reflectionKernel H 0 ψ α` equals `reflectionKernelAtZero H ψ α` identically. -/
theorem reflectionKernel_zero_eq [Fintype F] {a R₀ : ℕ} (H : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) :
    reflectionKernel (R₀ := R₀) H 0 ψ α = reflectionKernelAtZero (R₀ := R₀) H ψ α := by
  unfold reflectionKernel reflectionKernelAtZero
  have hV0 : (Finset.univ : Finset (V F 0)) = {0} := by
    ext θ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext ((mem_V_zero_iff F).mp θ.2)
  rw [add_zero, hV0, Finset.sum_singleton]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun w _ => ?_)
  have hinner : reflectionInnerAux H 0 ψ Q w.val 0 α = reflectionInner H ψ Q w.val α := by
    unfold reflectionInnerAux reflectionInner
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : IsCoprime A.val Q.val
    · rw [dite_eq_left h, dite_eq_left h]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r = 0
      · simp [hr]
      · simp [hr, residueChar_zero]
    · simp [h]
  rw [hinner]

/-- Nonnegativity telescoping inequality (equation after Lemma 2.5(2) in `main.tex`):
for any `L ≤ R₀ ≤ B` and `τ : ℕ`, `𝒦(R₀, 0)` is bounded by the telescoping sum of
`𝒦(r, j) - 𝒦(r, j + 1)` over `j < τ`, `r ∈ [L, B]` plus the tail `∑_{r ∈ [L, B]} 𝒦(r, τ)`. -/
theorem reflectionKernel_le_telescoped_diffs [Fintype F] {a : ℕ} (H : ℕ)
    (ψ : AddChar F ℂ) (α : M F a → ℂ) {L R₀ B : ℕ} (hLR : L ≤ R₀) (hRB : R₀ ≤ B) (τ : ℕ) :
    reflectionKernel (R₀ := R₀) H 0 ψ α ≤
      (∑ j ∈ range τ, ∑ r ∈ Finset.Icc L B,
        (reflectionKernel (R₀ := r) H j ψ α - reflectionKernel (R₀ := r) H (j + 1) ψ α)) +
      ∑ r ∈ Finset.Icc L B, reflectionKernel (R₀ := r) H τ ψ α := by
  have hsingle : reflectionKernel (R₀ := R₀) H 0 ψ α ≤
      ∑ r ∈ Finset.Icc L B, reflectionKernel (R₀ := r) H 0 ψ α :=
    Finset.single_le_sum (f := fun r => reflectionKernel (R₀ := r) H 0 ψ α)
      (fun r _ => reflectionKernel_nonneg H 0 ψ α) (Finset.mem_Icc.mpr ⟨hLR, hRB⟩)
  refine hsingle.trans_eq ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  induction τ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith

/-- Product of the four infinite-place twists equals the single twist by `fourTupleNumerator`. -/
theorem residueChar_fourTuple_theta [Fintype F] {a H J : ℕ} (ha : 0 < a)
    (ψ : AddChar F ℂ) (A₁ A₂ A₃ A₄ : M F a) (r₁ r₂ r₃ r₄ : V F H) (θ : V F J) :
    residueChar F ψ A₁.val (X ^ (a - H) * θ.val * r₁.val) *
    residueChar F ψ A₂.val (X ^ (a - H) * θ.val * r₂.val) *
    conj (residueChar F ψ A₃.val (X ^ (a - H) * θ.val * r₃.val)) *
    conj (residueChar F ψ A₄.val (X ^ (a - H) * θ.val * r₄.val)) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val *
          fourTupleNumerator A₁.val A₂.val A₃.val A₄.val r₁.val r₂.val r₃.val r₄.val) := by
  have h1 : residueChar F ψ A₁.val (X ^ (a - H) * θ.val * r₁.val) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val * (r₁.val * A₂.val * A₃.val * A₄.val)) := by
    unfold residueChar
    congr 1
    have hP : A₁.val * A₂.val * A₃.val * A₄.val = (A₂.val * A₃.val * A₄.val) * A₁.val := by ring
    have hN : X ^ (a - H) * θ.val * (r₁.val * A₂.val * A₃.val * A₄.val) =
        (A₂.val * A₃.val * A₄.val) * (X ^ (a - H) * θ.val * r₁.val) := by ring
    rw [hP, hN, residueCoeff_mul_left ((A₂.2.1.mul A₃.2.1).mul A₄.2.1) A₁.2.1 (A₁.2.2.symm ▸ ha)]
  have h2 : residueChar F ψ A₂.val (X ^ (a - H) * θ.val * r₂.val) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val * (r₂.val * A₁.val * A₃.val * A₄.val)) := by
    unfold residueChar
    congr 1
    have hP : A₁.val * A₂.val * A₃.val * A₄.val = (A₁.val * A₃.val * A₄.val) * A₂.val := by ring
    have hN : X ^ (a - H) * θ.val * (r₂.val * A₁.val * A₃.val * A₄.val) =
        (A₁.val * A₃.val * A₄.val) * (X ^ (a - H) * θ.val * r₂.val) := by ring
    rw [hP, hN, residueCoeff_mul_left ((A₁.2.1.mul A₃.2.1).mul A₄.2.1) A₂.2.1 (A₂.2.2.symm ▸ ha)]
  have h3 : conj (residueChar F ψ A₃.val (X ^ (a - H) * θ.val * r₃.val)) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val * -(r₃.val * A₁.val * A₂.val * A₄.val)) := by
    rw [conj_residueChar]
    unfold residueChar
    congr 1
    have hP : A₁.val * A₂.val * A₃.val * A₄.val = (A₁.val * A₂.val * A₄.val) * A₃.val := by ring
    have hN : X ^ (a - H) * θ.val * -(r₃.val * A₁.val * A₂.val * A₄.val) =
        (A₁.val * A₂.val * A₄.val) * -(X ^ (a - H) * θ.val * r₃.val) := by ring
    rw [hP, hN, residueCoeff_mul_left ((A₁.2.1.mul A₂.2.1).mul A₄.2.1) A₃.2.1 (A₃.2.2.symm ▸ ha)]
  have h4 : conj (residueChar F ψ A₄.val (X ^ (a - H) * θ.val * r₄.val)) =
      residueChar F ψ (A₁.val * A₂.val * A₃.val * A₄.val)
        (X ^ (a - H) * θ.val * -(r₄.val * A₁.val * A₂.val * A₃.val)) := by
    rw [conj_residueChar]
    unfold residueChar
    congr 1
    have hP : A₁.val * A₂.val * A₃.val * A₄.val = (A₁.val * A₂.val * A₃.val) * A₄.val := by ring
    have hN : X ^ (a - H) * θ.val * -(r₄.val * A₁.val * A₂.val * A₃.val) =
        (A₁.val * A₂.val * A₃.val) * -(X ^ (a - H) * θ.val * r₄.val) := by ring
    rw [hP, hN, residueCoeff_mul_left ((A₁.2.1.mul A₂.2.1).mul A₃.2.1) A₄.2.1 (A₄.2.2.symm ▸ ha)]
  rw [h1, h2, h3, h4, ← residueChar_add, ← residueChar_add, ← residueChar_add]
  congr 1
  unfold fourTupleNumerator
  ring

/-- `fourTupleNumerator` always has degree `< 3 * a + H`. -/
theorem fourTupleNumerator_mem_V {a H : ℕ}
    (A₁ A₂ A₃ A₄ : M F a) (r₁ r₂ r₃ r₄ : V F H) :
    fourTupleNumerator A₁.val A₂.val A₃.val A₄.val r₁.val r₂.val r₃.val r₄.val ∈ V F (3 * a + H) := by
  have hterm : ∀ (r : V F H) (B₁ B₂ B₃ : M F a),
      r.val * B₁.val * B₂.val * B₃.val ∈ V F (3 * a + H) := by
    intro r B₁ B₂ B₃
    by_cases hr : r.val = 0
    · rw [hr, zero_mul, zero_mul, zero_mul]; exact (V F (3 * a + H)).zero_mem
    · rw [Polynomial.mem_degreeLT]
      have hrlt : r.val.natDegree < H := by
        have h := Polynomial.mem_degreeLT.mp r.2
        rwa [degree_eq_natDegree hr, Nat.cast_lt] at h
      have hBm : (B₁.val * B₂.val * B₃.val).Monic := (B₁.2.1.mul B₂.2.1).mul B₃.2.1
      have hBdeg : (B₁.val * B₂.val * B₃.val).natDegree = 3 * a := by
        rw [(B₁.2.1.mul B₂.2.1).natDegree_mul B₃.2.1, B₁.2.1.natDegree_mul B₂.2.1,
          B₁.2.2, B₂.2.2, B₃.2.2]; omega
      have hEq : r.val * B₁.val * B₂.val * B₃.val = r.val * (B₁.val * B₂.val * B₃.val) := by ring
      rw [hEq, degree_eq_natDegree (mul_ne_zero hr hBm.ne_zero),
        natDegree_mul hr hBm.ne_zero, hBdeg, Nat.cast_lt]
      omega
  unfold fourTupleNumerator
  exact (V F (3 * a + H)).sub_mem
    ((V F (3 * a + H)).sub_mem
      ((V F (3 * a + H)).add_mem (hterm r₁ A₂ A₃ A₄) (hterm r₂ A₁ A₃ A₄))
      (hterm r₃ A₁ A₂ A₄))
    (hterm r₄ A₁ A₂ A₃)

/-- **Exact Infinite-Place `θ`-Orthogonality**:
For `0 < H`, `H ≤ a`, `J ≤ 3 * a + H`, `P ∈ M F (4 * a)`, and `𝒩 ∈ V F (3 * a + H)`:
`∑_{θ ∈ V F J} residueChar F ψ P (X^(a - H) * θ * 𝒩) = q^J` if `𝒩 ∈ V F (3 * a + H - J)`, else `0`. -/
theorem sum_V_theta_residueChar_eq_ite [Fintype F] {a H J : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (hJ : J ≤ 3 * a + H)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {P : F[X]} (hP : P ∈ M F (4 * a))
    {𝒩 : F[X]} (h𝒩 : 𝒩 ∈ V F (3 * a + H)) :
    (∑ θ : V F J, residueChar F ψ P (X ^ (a - H) * θ.val * 𝒩)) =
      if 𝒩 ∈ V F (3 * a + H - J) then (Fintype.card F : ℂ) ^ J else 0 := by
  let χ : AddChar (V F J) ℂ :=
    ψ.compAddMonoidHom
      { toFun := fun θ => residueCoeff F P (X ^ (a - H) * θ.val * 𝒩)
        map_zero' := by simp [residueCoeff_zero]
        map_add' := fun θ₁ θ₂ => by
          change residueCoeff F P (X ^ (a - H) * (θ₁.val + θ₂.val) * 𝒩) = _
          rw [mul_add, add_mul, residueCoeff_add] }
  have hχ_iff : χ = 0 ↔ 𝒩 ∈ V F (3 * a + H - J) := by
    rw [← AddChar.one_eq_zero, AddChar.eq_one_iff]
    constructor
    · intro hall
      by_contra hnot
      have h𝒩0 : 𝒩 ≠ 0 := fun hz => hnot (hz ▸ (V F (3 * a + H - J)).zero_mem)
      have h𝒩lt : 𝒩.natDegree < 3 * a + H := by
        have h := Polynomial.mem_degreeLT.mp h𝒩
        rwa [degree_eq_natDegree h𝒩0, Nat.cast_lt] at h
      have h𝒩ge : 3 * a + H - J ≤ 𝒩.natDegree := by
        by_contra hlt
        exact hnot (Polynomial.mem_degreeLT.mpr (by rw [degree_eq_natDegree h𝒩0, Nat.cast_lt]; omega))
      obtain ⟨c, hc⟩ := AddChar.ne_one_iff.mp hψ
      let j : ℕ := 3 * a + H - 1 - 𝒩.natDegree
      have hjlt : j < J := by omega
      let c' : F := c / 𝒩.leadingCoeff
      let θ : V F J := ⟨monomial j c', Polynomial.monomial_coe_mem_degreeLT ⟨j, hjlt⟩ c'⟩
      have hdeg_prod : (X ^ (a - H) * θ.val * 𝒩).degree < P.degree := by
        rw [degree_eq_natDegree hP.1.ne_zero, hP.2]
        have h1 : (X ^ (a - H) * θ.val).degree ≤ ((a - H + j : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]
          exact degree_mul_le_of_le (by rw [degree_X_pow]) (degree_monomial_le j c')
        have h2 : (X ^ (a - H) * θ.val * 𝒩).degree ≤ ((a - H + j + 𝒩.natDegree : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]
          exact degree_mul_le_of_le h1 degree_le_natDegree
        exact lt_of_le_of_lt h2 (by exact_mod_cast (show a - H + j + 𝒩.natDegree < 4 * a by omega))
      have hcoeff : residueCoeff F P (X ^ (a - H) * θ.val * 𝒩) = c := by
        unfold residueCoeff
        rw [(modByMonic_eq_self_iff hP.1).mpr hdeg_prod, hP.2]
        have hrew : X ^ (a - H) * monomial j c' * 𝒩 = monomial (a - H + j) c' * 𝒩 := by
          rw [show X ^ (a - H) = monomial (a - H) (1 : F) by simp [X_pow_eq_monomial],
            monomial_mul_monomial, one_mul]
        change (X ^ (a - H) * monomial j c' * 𝒩).coeff (4 * a - 1) = c
        rw [hrew, show 4 * a - 1 = 𝒩.natDegree + (a - H + j) by omega,
          coeff_monomial_mul, coeff_natDegree]
        exact div_mul_cancel₀ c (leadingCoeff_ne_zero.mpr h𝒩0)
      exact hc (by simpa [χ, hcoeff] using hall θ)
    · intro hmem θ
      change ψ (residueCoeff F P (X ^ (a - H) * θ.val * 𝒩)) = 1
      by_cases hθ0 : θ.val = 0
      · simp [hθ0, residueCoeff_zero, ψ.map_zero_eq_one]
      by_cases h𝒩0 : 𝒩 = 0
      · simp [h𝒩0, residueCoeff_zero, ψ.map_zero_eq_one]
      have hθlt : θ.val.natDegree < J := by
        have h := Polynomial.mem_degreeLT.mp θ.2
        rwa [degree_eq_natDegree hθ0, Nat.cast_lt] at h
      have h𝒩lt : 𝒩.natDegree < 3 * a + H - J := by
        have h := Polynomial.mem_degreeLT.mp hmem
        rwa [degree_eq_natDegree h𝒩0, Nat.cast_lt] at h
      have hlt_top : (X ^ (a - H) * θ.val * 𝒩).degree < ((4 * a - 1 : ℕ) : WithBot ℕ) := by
        have hne : X ^ (a - H) * θ.val * 𝒩 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (monic_X_pow _).ne_zero hθ0) h𝒩0
        rw [degree_eq_natDegree hne, natDegree_mul (mul_ne_zero (monic_X_pow _).ne_zero hθ0) h𝒩0,
          natDegree_mul (monic_X_pow _).ne_zero hθ0, natDegree_X_pow, Nat.cast_lt]
        omega
      have hlt_P : (X ^ (a - H) * θ.val * 𝒩).degree < P.degree := by
        rw [degree_eq_natDegree hP.1.ne_zero, hP.2]
        exact hlt_top.trans_le (by exact_mod_cast Nat.sub_le (4 * a) 1)
      unfold residueCoeff
      rw [(modByMonic_eq_self_iff hP.1).mpr hlt_P, hP.2,
        coeff_eq_zero_of_degree_lt hlt_top, ψ.map_zero_eq_one]
  change (∑ θ : V F J, χ θ) = _
  rw [AddChar.sum_eq_ite]
  by_cases hmem : 𝒩 ∈ V F (3 * a + H - J)
  · rw [ite_eq_left (hχ_iff.mpr hmem), ite_eq_left hmem, card_V, Nat.cast_pow]
  · rw [ite_eq_right (mt hχ_iff.mp hmem), ite_eq_right hmem]

/-- **Exact Ramanujan-Divisor Expansion of `reflectionKernel H J ψ α`**:
For every `0 < H`, `H ≤ a`, `J ≤ 3 * a + H`, averaging over `θ ∈ V F J` enforces
`fourTupleNumerator ∈ V F (3 * a + H - J)` and expresses `q^(4(a+H)+R₀) * reflectionKernel`
in terms of the `Q`-independent 4-tuple numerator and summed Ramanujan divisor sums! -/
theorem reflectionKernel_eq_filtered_ramanujan_sum [Fintype F] {a R₀ H J : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (hJ : J ≤ 3 * a + H)
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ) :
    (((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀) * reflectionKernel (R₀ := R₀) H J ψ α : ℝ) : ℂ) =
      ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
        if fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val x₁.2.val x₂.2.val x₃.2.val x₄.2.val
            ∈ V F (3 * a + H - J) then
          refl4Coeff ψ α x₁ x₂ x₃ x₄ *
            ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q =>
                IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)),
              ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                  x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
        else 0 := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  have hqJ_ne : ((Fintype.card F : ℂ) ^ J) ≠ 0 :=
    pow_ne_zero J (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have ha : 0 < a := lt_of_lt_of_le hH hHa
  -- First compute `q^(4(a+H)+R₀+J) * reflectionKernel`.
  have hmul_full :
      (((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀ + J) * reflectionKernel (R₀ := R₀) H J ψ α : ℝ) : ℂ) =
        ∑ θ : V F J, ∑ Q : M F R₀,
          ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
            ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ) := by
    unfold reflectionKernel
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne'), one_mul]
    simp only [Complex.ofReal_sum]
  -- Expand the 4th power at each `(θ, Q, w)`.
  have hpt : ∀ (θ : V F J) (Q : M F R₀),
      (∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ)) =
        ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
          if IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) then
            refl4Coeff ψ α x₁ x₂ x₃ x₄ *
              residueChar F ψ (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)
                (X ^ (a - H) * θ.val *
                  fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                    x₁.2.val x₂.2.val x₃.2.val x₄.2.val) *
              ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                  x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
          else 0 := by
    intro θ Q
    let S : Finset (M F a × V F H) :=
      (Finset.univ : Finset (M F a × V F H)).filter (fun x => IsCoprime x.1.val Q.val)
    let cTerm : M F a × V F H → ℂ := fun x =>
      reflCoeff ψ α x.1 x.2 * residueChar F ψ x.1.val (X ^ (a - H) * θ.val * x.2.val)
    have hrefl (w : F[X]) :
        reflectionInnerAux H J ψ Q w θ α =
          ∑ x ∈ S, cTerm x * residueChar F ψ Q.val (w * (x.2.val * modInv x.1.val Q.val)) := by
      unfold reflectionInnerAux
      have hSprod : S = ((Finset.univ : Finset (M F a)).filter (fun A => IsCoprime A.val Q.val)) ×ˢ
          (Finset.univ : Finset (V F H)) := by
        ext ⟨A, r⟩; simp [S]
      rw [hSprod, Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hA : IsCoprime A.val Q.val
      · rw [dite_eq_left hA, ite_eq_left hA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [cTerm]
        unfold reflCoeff modInv
        rw [dite_eq_left hA]
        by_cases hr : r = 0
        · simp [hr]
        · simp only [ite_eq_right hr]
          rw [mul_assoc w]
          ring
      · simp [hA]
    have hconj (w : F[X]) :
        conj (reflectionInnerAux H J ψ Q w θ α) =
          ∑ x ∈ S, conj (cTerm x) * residueChar F ψ Q.val (w * -(x.2.val * modInv x.1.val Q.val)) := by
      rw [hrefl w, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, conj_residueChar, mul_neg]
    have h4 (w : V F R₀) :
        ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ) =
          ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
            (cTerm x₁ * cTerm x₂ * conj (cTerm x₃) * conj (cTerm x₄)) *
              residueChar F ψ Q.val (w.val * fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
      have hnorm4 :
          ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ) =
            reflectionInnerAux H J ψ Q w.val θ α * reflectionInnerAux H J ψ Q w.val θ α *
              conj (reflectionInnerAux H J ψ Q w.val θ α) *
              conj (reflectionInnerAux H J ψ Q w.val θ α) := by
        have h2 : ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 2 : ℝ) : ℂ) =
            reflectionInnerAux H J ψ Q w.val θ α * conj (reflectionInnerAux H J ψ Q w.val θ α) := by
          rw [Complex.mul_conj']; push_cast; rfl
        have h4' : ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 4 : ℝ) : ℂ) =
            ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 2 : ℝ) : ℂ) *
              ((‖reflectionInnerAux H J ψ Q w.val θ α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h4', h2]; ring
      have h4prod (f₁ f₂ f₃ f₄ : (M F a × V F H) → ℂ) :
          (∑ x ∈ S, f₁ x) * (∑ x ∈ S, f₂ x) * (∑ x ∈ S, f₃ x) * (∑ x ∈ S, f₄ x) =
            ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃ * f₄ x₄ := by
        calc
          (∑ x ∈ S, f₁ x) * (∑ x ∈ S, f₂ x) * (∑ x ∈ S, f₃ x) * (∑ x ∈ S, f₄ x)
            = (∑ x₁ ∈ S, ∑ x₂ ∈ S, f₁ x₁ * f₂ x₂) * (∑ x₃ ∈ S, f₃ x₃) * (∑ x₄ ∈ S, f₄ x₄) := by
                rw [Finset.sum_mul_sum]
          _ = (∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃) * (∑ x₄ ∈ S, f₄ x₄) := by
                congr 1; rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S, f₁ x₁ * f₂ x₂ * f₃ x₃ * f₄ x₄ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      rw [hnorm4, hconj w.val, hrefl w.val, h4prod]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
        Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
      have hchar :
          residueChar F ψ Q.val (w.val * (x₁.2.val * modInv x₁.1.val Q.val)) *
          residueChar F ψ Q.val (w.val * (x₂.2.val * modInv x₂.1.val Q.val)) *
          residueChar F ψ Q.val (w.val * -(x₃.2.val * modInv x₃.1.val Q.val)) *
          residueChar F ψ Q.val (w.val * -(x₄.2.val * modInv x₄.1.val Q.val)) =
          residueChar F ψ Q.val (w.val * fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
            x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
        rw [← residueChar_add, ← residueChar_add, ← residueChar_add]
        congr 1; unfold fourTupleDelta; ring
      rw [← hchar]; ring
    simp_rw [h4]
    rw [Finset.sum_comm]
    have hcomm :
        (∑ x₁ ∈ S, ∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
            ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
              (cTerm x₁ * cTerm x₂ * conj (cTerm x₃) * conj (cTerm x₄)) *
                residueChar F ψ Q.val (w.val * fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                  x₁.2.val x₂.2.val x₃.2.val x₄.2.val)) =
          ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
            (cTerm x₁ * cTerm x₂ * conj (cTerm x₃) * conj (cTerm x₄)) *
              ramanujanSum ψ Q (fourTupleDelta Q.val x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₄ _ => ?_
      rw [← Finset.mul_sum]; rfl
    rw [hcomm]
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    by_cases h1 : IsCoprime x₁.1.val Q.val
    · rw [ite_eq_left h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases h2 : IsCoprime x₂.1.val Q.val
      · rw [ite_eq_left h2, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x₃ _ => ?_
        by_cases h3 : IsCoprime x₃.1.val Q.val
        · rw [ite_eq_left h3, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x₄ _ => ?_
          have hcop_iff : IsCoprime x₄.1.val Q.val ↔
              IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := by
            rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff]
            exact ⟨fun h4 => ⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, fun h => h.2.symm⟩
          by_cases h4 : IsCoprime x₄.1.val Q.val
          · rw [ite_eq_left h4, ite_eq_left (hcop_iff.mp h4), ramanujanSum_eq_sum_divisors ψ hψ Q]
            have hc4 : cTerm x₁ * cTerm x₂ * conj (cTerm x₃) * conj (cTerm x₄) =
                refl4Coeff ψ α x₁ x₂ x₃ x₄ *
                  residueChar F ψ (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)
                    (X ^ (a - H) * θ.val *
                      fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                        x₁.2.val x₂.2.val x₃.2.val x₄.2.val) := by
              dsimp only [cTerm]
              rw [map_mul, map_mul, ← residueChar_fourTuple_theta ha ψ x₁.1 x₂.1 x₃.1 x₄.1
                x₁.2 x₂.2 x₃.2 x₄.2 θ]
              unfold refl4Coeff; ring
            rw [hc4]
            congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext g
            simp only [Finset.mem_filter]
            refine and_congr_right fun hg => ?_
            exact dvd_fourTupleNumerator_iff ((mem_monicDivisors_iff Q.2.1.ne_zero).mp hg).2 h1 h2 h3 h4
          · rw [ite_eq_right h4, ite_eq_right (mt hcop_iff.mpr h4)]
        · rw [ite_eq_right h3]; symm
          refine Finset.sum_eq_zero fun x₄ _ => ?_
          have hnc : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
            rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h; exact h3 h.1.2.symm
          rw [ite_eq_right hnc]
      · rw [ite_eq_right h2]; symm
        refine Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun x₄ _ => ?_
        have hnc : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
          rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h
          exact h2 h.1.1.2.symm
        rw [ite_eq_right hnc]
    · rw [ite_eq_right h1]; symm
      refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun x₃ _ => Finset.sum_eq_zero fun x₄ _ => ?_
      have hnc : ¬ IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) := fun h => by
        rw [IsCoprime.mul_right_iff, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h
        exact h1 h.1.1.1.symm
      rw [ite_eq_right hnc]
  -- Swap `∑ θ, ∑ Q` inside `∑ x₁, x₂, x₃, x₄` and apply `sum_V_theta_residueChar_eq_ite`.
  have hfull_eq :
      (((Fintype.card F : ℝ) ^ (4 * (a + H) + R₀ + J) * reflectionKernel (R₀ := R₀) H J ψ α : ℝ) : ℂ) =
        (Fintype.card F : ℂ) ^ J *
          ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
            if fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val x₁.2.val x₂.2.val x₃.2.val x₄.2.val
                ∈ V F (3 * a + H - J) then
              refl4Coeff ψ α x₁ x₂ x₃ x₄ *
                ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q =>
                    IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)),
                  ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                    g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                      x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                    (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
            else 0 := by
    rw [hmul_full]
    simp_rw [hpt]
    -- Commute `∑ Q` inside `x₁..x₄`, then `∑ θ` inside `x₁..x₄`.
    have hswapQ : ∀ θ : V F J,
        (∑ Q : M F R₀, ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H,
            ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
              if IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val) then
                refl4Coeff ψ α x₁ x₂ x₃ x₄ *
                  residueChar F ψ (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)
                    (X ^ (a - H) * θ.val *
                      fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                        x₁.2.val x₂.2.val x₃.2.val x₄.2.val) *
                  ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                    g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                      x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                    (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree
              else 0) =
          ∑ x₁ : M F a × V F H, ∑ x₂ : M F a × V F H, ∑ x₃ : M F a × V F H, ∑ x₄ : M F a × V F H,
            residueChar F ψ (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)
              (X ^ (a - H) * θ.val *
                fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                  x₁.2.val x₂.2.val x₃.2.val x₄.2.val) *
            (refl4Coeff ψ α x₁ x₂ x₃ x₄ *
              ∑ Q ∈ (Finset.univ : Finset (M F R₀)).filter (fun Q =>
                  IsCoprime Q.val (x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val)),
                ∑ g ∈ (monicDivisors Q.val).filter (fun g =>
                  g ∣ fourTupleNumerator x₁.1.val x₂.1.val x₃.1.val x₄.1.val
                    x₁.2.val x₂.2.val x₃.2.val x₄.2.val),
                  (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree) := by
      intro θ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₄ _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc, mul_comm (refl4Coeff _ _ _ _ _ _)]
    simp_rw [hswapQ]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    rw [← Finset.sum_mul]
    have hP4 : x₁.1.val * x₂.1.val * x₃.1.val * x₄.1.val ∈ M F (4 * a) := by
      refine ⟨((x₁.1.2.1.mul x₂.1.2.1).mul x₃.1.2.1).mul x₄.1.2.1, ?_⟩
      rw [((x₁.1.2.1.mul x₂.1.2.1).mul x₃.1.2.1).natDegree_mul x₄.1.2.1,
        (x₁.1.2.1.mul x₂.1.2.1).natDegree_mul x₃.1.2.1,
        x₁.1.2.1.natDegree_mul x₂.1.2.1, x₁.1.2.2, x₂.1.2.2, x₃.1.2.2, x₄.1.2.2]
      omega
    rw [sum_V_theta_residueChar_eq_ite hH hHa hJ ψ hψ hP4
      (fourTupleNumerator_mem_V x₁.1 x₂.1 x₃.1 x₄.1 x₁.2 x₂.2 x₃.2 x₄.2)]
    split_ifs <;> simp
  apply mul_left_cancel₀ hqJ_ne
  rw [← hfull_eq]
  push_cast
  rw [pow_add]
  ring

/-! ### 2.2 Elementary Counting Lemmas for Diagonal (`𝒩 = 0`) and `θ`-Filtered (`𝒩 ∈ V_{3a+H-J}`) 4-Tuples -/

/-- Number of polynomials `r ∈ V F h` satisfying `B ∣ r - c` is at most `q ^ (h - deg B)`
for ANY nonzero `B : F[X]` and ANY `h : ℕ` (including when `deg B ≥ h`, giving `≤ 1`). -/
theorem card_V_dvd_sub_le [Fintype F] {B : F[X]} (hB : B ≠ 0) (c : F[X]) (h : ℕ) :
    ((Finset.univ : Finset (V F h)).filter (fun r => B ∣ r.val - c)).card ≤
      (Fintype.card F) ^ (h - B.natDegree) := by
  let S := (Finset.univ : Finset (V F h)).filter (fun r => B ∣ r.val - c)
  by_cases hempty : S.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hempty
    have hr₀dvd : B ∣ r₀.val - c := (Finset.mem_filter.mp hr₀).2
    let φ : V F h → V F (h - B.natDegree) := fun r =>
      if hd : B ∣ r.val - r₀.val then
        ⟨(r.val - r₀.val) / B, Polynomial.mem_degreeLT.mpr (by
          by_cases hq : (r.val - r₀.val) / B = 0
          · simp [hq]
          · have hmul : B * ((r.val - r₀.val) / B) = r.val - r₀.val :=
              EuclideanDomain.mul_div_cancel' hB hd
            have hdiff_ne : r.val - r₀.val ≠ 0 := by rw [← hmul]; exact mul_ne_zero hB hq
            have hdiff_mem : r.val - r₀.val ∈ V F h := (V F h).sub_mem r.2 r₀.2
            have hdiff_lt : (r.val - r₀.val).natDegree < h := by
              have hm := Polynomial.mem_degreeLT.mp hdiff_mem
              rwa [degree_eq_natDegree hdiff_ne, Nat.cast_lt] at hm
            have hdeg := congrArg Polynomial.natDegree hmul
            rw [natDegree_mul hB hq] at hdeg
            rw [degree_eq_natDegree hq, Nat.cast_lt]
            omega)⟩
      else 0
    have hcard : S.card ≤ Fintype.card (V F (h - B.natDegree)) := by
      refine Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) ?_
      intro r₁ hr₁ r₂ hr₂ hEq
      have hd₁ : B ∣ r₁.val - r₀.val := by
        have h1 := (Finset.mem_filter.mp hr₁).2
        simpa [sub_sub_sub_cancel_right] using dvd_sub h1 hr₀dvd
      have hd₂ : B ∣ r₂.val - r₀.val := by
        have h2 := (Finset.mem_filter.mp hr₂).2
        simpa [sub_sub_sub_cancel_right] using dvd_sub h2 hr₀dvd
      simp only [φ, dite_eq_left hd₁, dite_eq_left hd₂] at hEq
      have hdiv : (r₁.val - r₀.val) / B = (r₂.val - r₀.val) / B := congrArg Subtype.val hEq
      have hsub : r₁.val - r₀.val = r₂.val - r₀.val := by
        rw [← EuclideanDomain.mul_div_cancel' hB hd₁, ← EuclideanDomain.mul_div_cancel' hB hd₂, hdiv]
      exact Subtype.ext (sub_left_inj.mp hsub)
    exact hcard.trans_eq (card_V F _)
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- **Unconditional Off-Diagonal / `θ`-Filtered 4-Tuple Counting Bound (`0 ≤ J ≤ 2 * H`)**:
For EVERY `0 < H`, `H ≤ a`, and `J ≤ 2 * H`:
`#{(x₁, x₂, x₃, x₄) : fourTupleNumerator ∈ V F (3 * a + H - J)} ≤ (1 + H + H * q) * q ^ (4 * (a + H) - J)`. -/
theorem card_fourTupleNumerator_mem_V_le [Fintype F] {a H J : ℕ}
    (hH : 0 < H) (hHa : H ≤ a) (hJ : J ≤ 2 * H) :
    ((Finset.univ : Finset ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H))).filter
      (fun t => fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
        t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val ∈ V F (3 * a + H - J))).card ≤
      (1 + H + H * Fintype.card F) * (Fintype.card F) ^ (4 * (a + H) - J) := by
  let q := Fintype.card F
  -- Step 1: Bound the kernel count `K(A₁, A₂) = #{(r₁, r₂) ∈ (V F H)^2 : r₁ A₂ + r₂ A₁ ∈ V F (a + H - J)}`.
  let Kset : Finset ((M F a × M F a) × (V F H × V F H)) :=
    Finset.univ.filter fun p => p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val ∈ V F (a + H - J)
  -- Split `Kset` into three pieces: `r₂ = 0`, `r₂ ≠ 0 ∧ rem = 0`, `r₂ ≠ 0 ∧ rem ≠ 0`.
  let K1 := Kset.filter fun p => p.2.2 = 0
  let K2 := Kset.filter fun p => p.2.2 ≠ 0 ∧ p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val = 0
  let K3 := Kset.filter fun p => p.2.2 ≠ 0 ∧ p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val ≠ 0
  have hKsplit : Kset.card ≤ K1.card + K2.card + K3.card := by
    have hsub : Kset ⊆ K1 ∪ (K2 ∪ K3) := by
      intro p hp
      by_cases hr2 : p.2.2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hr2⟩)
      · by_cases hrem : p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val = 0
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hr2, hrem⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hr2, hrem⟩))
    calc
      Kset.card ≤ (K1 ∪ (K2 ∪ K3)).card := Finset.card_le_card hsub
      _ ≤ K1.card + (K2 ∪ K3).card := Finset.card_union_le _ _
      _ ≤ K1.card + (K2.card + K3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = K1.card + K2.card + K3.card := by omega
  -- Piece 1 (`r₂ = 0`): `r₁ * A₂ ∈ V F (a + H - J) ↔ r₁ ∈ V F (H - J)`.
  have hK1 : K1.card ≤ q ^ (2 * a + 2 * H - J) := by
    let φ : ((M F a × M F a) × (V F H × V F H)) → M F a × M F a × V F (H - J) := fun p =>
      if hr : p.2.1.val ∈ V F (H - J) then (p.1.1, p.1.2, ⟨p.2.1.val, hr⟩)
      else (p.1.1, p.1.2, 0)
    have hcard : K1.card ≤ Fintype.card (M F a × M F a × V F (H - J)) := by
      refine Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) ?_
      intro p hp p' hp' hEq
      have hmem1 : p.2.1.val ∈ V F (H - J) := by
        have hK := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hr2 : p.2.2.val = 0 := congrArg Subtype.val (Finset.mem_filter.mp hp).2
        rw [hr2, zero_mul, add_zero] at hK
        rw [Polynomial.mem_degreeLT]
        by_cases hr1 : p.2.1.val = 0
        · simp [hr1]
        · have hlt := Polynomial.mem_degreeLT.mp hK
          rw [degree_eq_natDegree (mul_ne_zero hr1 p.1.2.2.1.ne_zero),
            natDegree_mul hr1 p.1.2.2.1.ne_zero, p.1.2.2.2, Nat.cast_lt] at hlt
          rw [degree_eq_natDegree hr1, Nat.cast_lt]
          omega
      have hmem2 : p'.2.1.val ∈ V F (H - J) := by
        have hK := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2
        have hr2 : p'.2.2.val = 0 := congrArg Subtype.val (Finset.mem_filter.mp hp').2
        rw [hr2, zero_mul, add_zero] at hK
        rw [Polynomial.mem_degreeLT]
        by_cases hr1 : p'.2.1.val = 0
        · simp [hr1]
        · have hlt := Polynomial.mem_degreeLT.mp hK
          rw [degree_eq_natDegree (mul_ne_zero hr1 p'.1.2.2.1.ne_zero),
            natDegree_mul hr1 p'.1.2.2.1.ne_zero, p'.1.2.2.2, Nat.cast_lt] at hlt
          rw [degree_eq_natDegree hr1, Nat.cast_lt]
          omega
      dsimp only [φ] at hEq
      rw [dite_eq_left hmem1, dite_eq_left hmem2] at hEq
      have h1 := (Prod.mk.inj hEq).1
      have h2 := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      have h3 := congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj hEq).2).2
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext (Subtype.ext h3)
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm))
    calc
      K1.card ≤ Fintype.card (M F a × M F a × V F (H - J)) := hcard
      _ = q ^ (a + a + (H - J)) := by
          simp only [Fintype.card_prod, card_M, card_V, q]
          rw [← pow_add, ← pow_add, add_assoc]
      _ ≤ q ^ (2 * a + 2 * H - J) :=
          Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)
  -- Piece 2 (`r₂ ≠ 0 ∧ r₁ A₂ + r₂ A₁ = 0`): cancel `g = normalize (gcd A₂ r₂)` of degree `d < H`.
  have hK2 : K2.card ≤ H * q ^ (2 * a + 2 * H - J) := by
    -- Partition `K2` by `d = (EuclideanDomain.gcd A₂ r₂).natDegree < H`.
    let K2d (d : ℕ) := K2.filter fun p => (EuclideanDomain.gcd p.1.2.val p.2.2.val).natDegree = d
    have hK2part : K2.card = ∑ d ∈ range H, (K2d d).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_range, K2d, Finset.mem_filter]
        constructor
        · intro hp
          have hr2 : p.2.2.val ≠ 0 := fun h => (Finset.mem_filter.mp hp).2.1 (Subtype.ext h)
          have hgcd_le := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right p.1.2.val p.2.2.val) hr2
          have hr2_lt : p.2.2.val.natDegree < H := by
            have h := Polynomial.mem_degreeLT.mp p.2.2.2
            rwa [degree_eq_natDegree hr2, Nat.cast_lt] at h
          exact ⟨_, lt_of_le_of_lt hgcd_le hr2_lt, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro d₁ _ d₂ _ hne
        change Disjoint (K2d d₁) (K2d d₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    have hK2d_le : ∀ d ∈ range H, (K2d d).card ≤ q ^ (a + H) := by
      intro d hd
      have hdH : d < H := mem_range.mp hd
      let ψmap : ((M F a × M F a) × (V F H × V F H)) →
          M F d × M F (a - d) × V F (H - d) × M F d := fun p =>
        let g := normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val)
        if hcond : g.Monic ∧ g.natDegree = d ∧ g ∣ p.1.2.val ∧ g ∣ p.2.2.val ∧
            (p.1.2.val / g) ∣ p.1.1.val then
          let A2' := p.1.2.val / g
          have hA2'm : A2'.Monic := hcond.1.of_mul_monic_left
            ((EuclideanDomain.mul_div_cancel' hcond.1.ne_zero hcond.2.2.1).symm ▸ p.1.2.2.1)
          have hA2'd : A2'.natDegree = a - d := by
            have h := congrArg Polynomial.natDegree
              (EuclideanDomain.mul_div_cancel' hcond.1.ne_zero hcond.2.2.1)
            rw [hcond.1.natDegree_mul hA2'm, hcond.2.1, p.1.2.2.2] at h; omega
          have hr2'mem : p.2.2.val / g ∈ V F (H - d) := Polynomial.mem_degreeLT.mpr (by
            by_cases h0 : p.2.2.val / g = 0
            · simp [h0]
            · have hmul := EuclideanDomain.mul_div_cancel' hcond.1.ne_zero hcond.2.2.2.1
              have hr2ne : p.2.2.val ≠ 0 := by rw [← hmul]; exact mul_ne_zero hcond.1.ne_zero h0
              have hr2lt : p.2.2.val.natDegree < H := by
                have h := Polynomial.mem_degreeLT.mp p.2.2.2
                rwa [degree_eq_natDegree hr2ne, Nat.cast_lt] at h
              have hdeg := congrArg Polynomial.natDegree hmul
              rw [natDegree_mul hcond.1.ne_zero h0, hcond.2.1] at hdeg
              rw [degree_eq_natDegree h0, Nat.cast_lt]; omega)
          let G1 := p.1.1.val / A2'
          have hG1m : G1.Monic := hA2'm.of_mul_monic_left
            ((EuclideanDomain.mul_div_cancel' hA2'm.ne_zero hcond.2.2.2.2).symm ▸ p.1.1.2.1)
          have hG1d : G1.natDegree = d := by
            have h := congrArg Polynomial.natDegree
              (EuclideanDomain.mul_div_cancel' hA2'm.ne_zero hcond.2.2.2.2)
            rw [hA2'm.natDegree_mul hG1m, hA2'd, p.1.1.2.2] at h; omega
          (⟨g, hcond.1, hcond.2.1⟩, ⟨A2', hA2'm, hA2'd⟩, ⟨p.2.2.val / g, hr2'mem⟩, ⟨G1, hG1m, hG1d⟩)
        else (⟨X ^ d, monic_X_pow d, natDegree_X_pow d⟩,
              ⟨X ^ (a - d), monic_X_pow _, natDegree_X_pow _⟩, 0,
              ⟨X ^ d, monic_X_pow d, natDegree_X_pow d⟩)
      have hcond_of_mem : ∀ p ∈ K2d d,
          let g := normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val)
          g.Monic ∧ g.natDegree = d ∧ g ∣ p.1.2.val ∧ g ∣ p.2.2.val ∧
            (p.1.2.val / g) ∣ p.1.1.val := by
        intro p hp
        have hK2p := (Finset.mem_filter.mp hp).1
        have hdeg0 := (Finset.mem_filter.mp hp).2
        have hzero := (Finset.mem_filter.mp hK2p).2.2
        have hgcd_ne : EuclideanDomain.gcd p.1.2.val p.2.2.val ≠ 0 := fun hz =>
          p.1.2.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left p.1.2.val p.2.2.val))
        let g := normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val)
        have hgm : g.Monic := Polynomial.monic_normalize hgcd_ne
        have hgd : g.natDegree = d :=
          (normalizedFactors_and_natDegree_normalize hgcd_ne).2.trans hdeg0
        have hassoc : Associated g (EuclideanDomain.gcd p.1.2.val p.2.2.val) :=
          normalize_associated _
        have hgA2 : g ∣ p.1.2.val :=
          hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
        have hgr2 : g ∣ p.2.2.val :=
          hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
        have hcop : IsCoprime (p.1.2.val / g) (p.2.2.val / g) := by
          let u := EuclideanDomain.gcdA p.1.2.val p.2.2.val
          let v := EuclideanDomain.gcdB p.1.2.val p.2.2.val
          have huv : EuclideanDomain.gcd p.1.2.val p.2.2.val = p.1.2.val * u + p.2.2.val * v :=
            EuclideanDomain.gcd_eq_gcd_ab p.1.2.val p.2.2.val
          obtain ⟨w, hw⟩ := hassoc.symm
          obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
          have hgc : EuclideanDomain.gcd p.1.2.val p.2.2.val * C c = g := by simpa [hc] using hw
          refine ⟨u * C c, v * C c, ?_⟩
          apply mul_left_cancel₀ hgm.ne_zero
          have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgA2
          have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgr2
          linear_combination u * C c * h1 + v * C c * h2 - C c * huv + hgc
        have hA2'dvd : p.1.2.val / g ∣ p.1.1.val := by
          have hdvd_mul : p.1.2.val / g ∣ (p.2.2.val / g) * p.1.1.val := by
            refine ⟨-p.2.1.val, ?_⟩
            apply mul_left_cancel₀ hgm.ne_zero
            have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgA2
            have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgr2
            linear_combination p.1.1.val * h2 + p.2.1.val * h1 + hzero
          exact hcop.dvd_of_dvd_mul_left hdvd_mul
        exact ⟨hgm, hgd, hgA2, hgr2, hA2'dvd⟩
      have hcard : (K2d d).card ≤ Fintype.card (M F d × M F (a - d) × V F (H - d) × M F d) := by
        refine Finset.card_le_card_of_injOn ψmap (fun _ _ => Finset.mem_univ _) ?_
        intro p hp p' hp' hEq
        have hc1 := hcond_of_mem p hp
        have hc2 := hcond_of_mem p' hp'
        simp only [ψmap, dite_eq_left hc1, dite_eq_left hc2] at hEq
        have hg_eq : normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val) =
            normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val) :=
          congrArg Subtype.val (Prod.mk.inj hEq).1
        have hA2'_eq : p.1.2.val / normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val) =
            p'.1.2.val / normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val) :=
          congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj hEq).2).1
        have hr2'_eq : p.2.2.val / normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val) =
            p'.2.2.val / normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val) :=
          congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1
        have hG1_eq : p.1.1.val / (p.1.2.val / normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val)) =
            p'.1.1.val / (p'.1.2.val / normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val)) :=
          congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).2
        have hA2_eq : p.1.2.val = p'.1.2.val := by
          rw [← EuclideanDomain.mul_div_cancel' hc1.1.ne_zero hc1.2.2.1,
            ← EuclideanDomain.mul_div_cancel' hc2.1.ne_zero hc2.2.2.1, hA2'_eq, hg_eq]
        have hr2_eq : p.2.2.val = p'.2.2.val := by
          rw [← EuclideanDomain.mul_div_cancel' hc1.1.ne_zero hc1.2.2.2.1,
            ← EuclideanDomain.mul_div_cancel' hc2.1.ne_zero hc2.2.2.2.1, hr2'_eq, hg_eq]
        have hA2'_ne1 : p.1.2.val / normalize (EuclideanDomain.gcd p.1.2.val p.2.2.val) ≠ 0 := by
          intro hz
          have hm := EuclideanDomain.mul_div_cancel' hc1.1.ne_zero hc1.2.2.1
          rw [hz, mul_zero] at hm
          exact p.1.2.2.1.ne_zero hm.symm
        have hA2'_ne2 : p'.1.2.val / normalize (EuclideanDomain.gcd p'.1.2.val p'.2.2.val) ≠ 0 :=
          hA2'_eq ▸ hA2'_ne1
        have hA1_eq : p.1.1.val = p'.1.1.val := by
          rw [← EuclideanDomain.mul_div_cancel' hA2'_ne1 hc1.2.2.2.2,
            ← EuclideanDomain.mul_div_cancel' hA2'_ne2 hc2.2.2.2.2, hG1_eq, hA2'_eq]
        have hr1_eq : p.2.1.val = p'.2.1.val := by
          have hz1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
          have hz2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2.2
          apply mul_right_cancel₀ p.1.2.2.1.ne_zero
          rw [hA2_eq, hr2_eq, hA1_eq] at hz1
          rw [hA2_eq]
          linear_combination hz1 - hz2
        exact Prod.ext (Prod.ext (Subtype.ext hA1_eq) (Subtype.ext hA2_eq))
          (Prod.ext (Subtype.ext hr1_eq) (Subtype.ext hr2_eq))
      calc
        (K2d d).card ≤ Fintype.card (M F d × M F (a - d) × V F (H - d) × M F d) := hcard
        _ = q ^ (d + (a - d) + (H - d) + d) := by
            simp only [Fintype.card_prod, card_M, card_V, q]
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1; omega
        _ = q ^ (a + H) := by congr 1; omega
    rw [hK2part]
    calc
      ∑ d ∈ range H, (K2d d).card
        ≤ ∑ _d ∈ range H, q ^ (a + H) := Finset.sum_le_sum hK2d_le
      _ = H * q ^ (a + H) := by simp
      _ ≤ H * q ^ (2 * a + 2 * H - J) :=
          Nat.mul_le_mul_left H (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega))
  -- Piece 3 (`r₂ ≠ 0 ∧ rem ≠ 0`): group by `(A₂, v = r₂)` and count `(rem, u = r₁ + r₂)`.
  have hK3 : K3.card ≤ H * q * q ^ (2 * a + 2 * H - J) := by
    let Fiber (A₂ : M F a) (v : V F H) :=
      K3.filter fun p => p.1.2 = A₂ ∧ p.2.2 = v
    have hK3part : K3.card = ∑ A₂ : M F a, ∑ v ∈ (Finset.univ : Finset (V F H)).filter (· ≠ 0),
        (Fiber A₂ v).card := by
      rw [← Finset.sum_product']
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_filter, Fiber]
        constructor
        · intro hp
          exact ⟨(p.1.2, p.2.2), (Finset.mem_filter.mp hp).2.1, hp, rfl, rfl⟩
        · rintro ⟨⟨_, _⟩, _, hp, _, _⟩; exact hp
      · intro x _ y _ hne
        change Disjoint (Fiber x.1 x.2) (Fiber y.1 y.2)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hFiber_le : ∀ (A₂ : M F a) (v : V F H), v ≠ 0 →
        (Fiber A₂ v).card ≤ q ^ (a + 2 * H - J - v.val.natDegree) := by
      intro A₂ v hv
      have hv0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
      have hvlt : v.val.natDegree < H := by
        have h := Polynomial.mem_degreeLT.mp v.2
        rwa [degree_eq_natDegree hv0, Nat.cast_lt] at h
      let g := normalize (EuclideanDomain.gcd A₂.val v.val)
      have hgcd_ne : EuclideanDomain.gcd A₂.val v.val ≠ 0 := fun hz =>
        A₂.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left A₂.val v.val))
      have hgm : g.Monic := Polynomial.monic_normalize hgcd_ne
      have hassoc : Associated g (EuclideanDomain.gcd A₂.val v.val) := normalize_associated _
      have hgA2 : g ∣ A₂.val := hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hgv : g ∣ v.val := hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have hg_le_v : g.natDegree ≤ v.val.natDegree := natDegree_le_of_dvd hgv hv0
      -- If `g.natDegree ≥ a + H - J`, `Fiber A₂ v` is empty (since `g ∣ rem ≠ 0` and `rem ∈ V(a+H-J)`).
      by_cases hgL : g.natDegree < a + H - J
      · -- Map each `p ∈ Fiber A₂ v` to `(rem, u)` where `rem = r₁ A₂ + r₂ A₁` and `u = r₁ + r₂`.
        let RemSet : Finset (V F (a + H - J)) :=
          Finset.univ.filter fun rem => g ∣ rem.val
        let USet (rem : V F (a + H - J)) : Finset (V F H) :=
          Finset.univ.filter fun u => v.val ∣ rem.val - u.val * A₂.val
        have hrem_card : RemSet.card ≤ q ^ (a + H - J - g.natDegree) := by
          simpa only [RemSet, sub_zero] using card_V_dvd_sub_le hgm.ne_zero 0 (a + H - J)
        have hu_card : ∀ rem : V F (a + H - J), (USet rem).card ≤ q ^ (H - (v.val.natDegree - g.natDegree)) := by
          intro rem
          let m := v.val / g
          have hm_ne : m ≠ 0 := fun hz => by
            have h := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgv
            change g * m = v.val at h
            rw [hz, mul_zero] at h; exact hv0 h.symm
          have hm_deg : m.natDegree = v.val.natDegree - g.natDegree := by
            have h := congrArg Polynomial.natDegree (EuclideanDomain.mul_div_cancel' hgm.ne_zero hgv)
            change (g * m).natDegree = v.val.natDegree at h
            rw [natDegree_mul hgm.ne_zero hm_ne] at h; omega
          have hcop : IsCoprime (A₂.val / g) m := by
            let u0 := EuclideanDomain.gcdA A₂.val v.val
            let v0 := EuclideanDomain.gcdB A₂.val v.val
            have huv : EuclideanDomain.gcd A₂.val v.val = A₂.val * u0 + v.val * v0 :=
              EuclideanDomain.gcd_eq_gcd_ab A₂.val v.val
            obtain ⟨w, hw⟩ := hassoc.symm
            obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
            have hgc : EuclideanDomain.gcd A₂.val v.val * C c = g := by simpa [hc] using hw
            refine ⟨u0 * C c, v0 * C c, ?_⟩
            apply mul_left_cancel₀ hgm.ne_zero
            have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgA2
            have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgv
            change g * m = v.val at h2
            linear_combination u0 * C c * h1 + v0 * C c * h2 - C c * huv + hgc
          by_cases hne : (USet rem).Nonempty
          · obtain ⟨u₀, hu₀⟩ := hne
            have hu₀dvd : v.val ∣ rem.val - u₀.val * A₂.val := (Finset.mem_filter.mp hu₀).2
            have hsub : USet rem ⊆ (Finset.univ : Finset (V F H)).filter (fun u => m ∣ u.val - u₀.val) := by
              intro u hu
              have hudvd : v.val ∣ rem.val - u.val * A₂.val := (Finset.mem_filter.mp hu).2
              have hdiff : v.val ∣ (u.val - u₀.val) * A₂.val := by
                have h := dvd_sub hu₀dvd hudvd
                simpa [sub_mul] using h
              have hm_dvd : m ∣ (u.val - u₀.val) * (A₂.val / g) := by
                obtain ⟨t, ht⟩ := hdiff
                refine ⟨t, ?_⟩
                apply mul_left_cancel₀ hgm.ne_zero
                have h1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgA2
                have h2 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hgv
                linear_combination (u.val - u₀.val) * h1 - t * h2 + ht
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hcop.symm.dvd_of_dvd_mul_right hm_dvd⟩
            exact (Finset.card_le_card hsub).trans
              (hm_deg ▸ card_V_dvd_sub_le hm_ne u₀.val H)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
        -- Inject `Fiber A₂ v` into `RemSet.sigma USet`.
        let toPair : ((M F a × M F a) × (V F H × V F H)) →
            Σ _rem : V F (a + H - J), V F H := fun p =>
          if hrem : p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val ∈ V F (a + H - J) then
            ⟨⟨p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val, hrem⟩, p.2.1 + p.2.2⟩
          else ⟨0, 0⟩
        have hinj_card : (Fiber A₂ v).card ≤ (RemSet.sigma USet).card := by
          refine Finset.card_le_card_of_injOn toPair (fun p hp => ?_) (fun p hp p' hp' hEq => ?_)
          · have hK3p := (Finset.mem_filter.mp hp).1
            have hA2v := (Finset.mem_filter.mp hp).2
            have hrem_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hK3p).1).2
            dsimp only [toPair]
            rw [dite_eq_left hrem_mem]
            refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            · change g ∣ p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val
              rw [hA2v.1, hA2v.2]
              exact dvd_add (dvd_mul_of_dvd_right hgA2 _) (dvd_mul_of_dvd_left hgv _)
            · refine ⟨p.1.1.val - A₂.val, ?_⟩
              change (p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val) -
                (p.2.1.val + p.2.2.val) * A₂.val = v.val * (p.1.1.val - A₂.val)
              rw [hA2v.1, hA2v.2]
              ring
          · have hrem1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
            have hrem2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).1).2
            have hA2v1 := (Finset.mem_filter.mp hp).2
            have hA2v2 := (Finset.mem_filter.mp hp').2
            dsimp only [toPair] at hEq
            rw [dite_eq_left hrem1, dite_eq_left hrem2] at hEq
            have hrem_eq : p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val =
                p'.2.1.val * p'.1.2.val + p'.2.2.val * p'.1.1.val :=
              congrArg (fun x : Σ _rem : V F (a + H - J), V F H => x.1.val) hEq
            have hu_eq : p.2.1 + p.2.2 = p'.2.1 + p'.2.2 := by
              have h := congrArg Sigma.snd hEq
              exact eq_of_heq (by simpa using h)
            have hr1_eq : p.2.1 = p'.2.1 := by
              rw [hA2v1.2, hA2v2.2] at hu_eq
              exact add_right_cancel hu_eq
            have hA1_eq : p.1.1.val = p'.1.1.val := by
              apply mul_left_cancel₀ hv0
              rw [hA2v1.1, hA2v1.2, hA2v2.1, hA2v2.2, hr1_eq] at hrem_eq
              linear_combination hrem_eq
            exact Prod.ext
              (Prod.ext (Subtype.ext hA1_eq) (hA2v1.1.trans hA2v2.1.symm))
              (Prod.ext hr1_eq (hA2v1.2.trans hA2v2.2.symm))
        calc
          (Fiber A₂ v).card ≤ (RemSet.sigma USet).card := hinj_card
          _ = ∑ rem ∈ RemSet, (USet rem).card := Finset.card_sigma _ _
          _ ≤ ∑ _rem ∈ RemSet, q ^ (H - (v.val.natDegree - g.natDegree)) :=
              Finset.sum_le_sum fun rem _ => hu_card rem
          _ = RemSet.card * q ^ (H - (v.val.natDegree - g.natDegree)) := by simp
          _ ≤ q ^ (a + H - J - g.natDegree) * q ^ (H - (v.val.natDegree - g.natDegree)) :=
              Nat.mul_le_mul_right _ hrem_card
          _ = q ^ (a + 2 * H - J - v.val.natDegree) := by
              rw [← pow_add]; congr 1; omega
      · have hempty : Fiber A₂ v = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hpK3 hA2v
          have hrem_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hpK3).1).2
          have hrem_ne := (Finset.mem_filter.mp hpK3).2.2
          have hgdvd : g ∣ p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val := by
            rw [hA2v.1, hA2v.2]
            exact dvd_add (dvd_mul_of_dvd_right hgA2 _) (dvd_mul_of_dvd_left hgv _)
          have hle := natDegree_le_of_dvd hgdvd hrem_ne
          have hlt : (p.2.1.val * p.1.2.val + p.2.2.val * p.1.1.val).natDegree < a + H - J := by
            have h := Polynomial.mem_degreeLT.mp hrem_mem
            rwa [degree_eq_natDegree hrem_ne, Nat.cast_lt] at h
          omega
        rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    -- Sum `hFiber_le` over `v ≠ 0` grouped by `d = v.val.natDegree < H`, and over `A₂ ∈ M F a`.
    have hsum_v : ∀ A₂ : M F a,
        (∑ v ∈ (Finset.univ : Finset (V F H)).filter (· ≠ 0), (Fiber A₂ v).card) ≤
          H * q * q ^ (a + 2 * H - J) := by
      intro A₂
      let Vd (d : ℕ) : Finset (V F H) :=
        ((Finset.univ : Finset (V F H)).filter (· ≠ 0)).filter fun v => v.val.natDegree = d
      have hVpart :
          (∑ v ∈ (Finset.univ : Finset (V F H)).filter (· ≠ 0), (Fiber A₂ v).card) =
            ∑ d ∈ range H, ∑ v ∈ Vd d, (Fiber A₂ v).card := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_range, Vd, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hv
            have hv0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
            have hvlt : v.val.natDegree < H := by
              have h := Polynomial.mem_degreeLT.mp v.2
              rwa [degree_eq_natDegree hv0, Nat.cast_lt] at h
            exact ⟨v.val.natDegree, hvlt, hv, rfl⟩
          · rintro ⟨_, _, hv, _⟩; exact hv
        · intro d₁ _ d₂ _ hne
          change Disjoint (Vd d₁) (Vd d₂)
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
      have hVd_card : ∀ d ∈ range H, (Vd d).card ≤ q ^ (d + 1) := by
        intro d hd
        let emb : V F H → V F (d + 1) := fun v =>
          if hlt : v.val.degree < ((d + 1 : ℕ) : WithBot ℕ) then ⟨v.val, Polynomial.mem_degreeLT.mpr hlt⟩
          else 0
        have hc : (Vd d).card ≤ Fintype.card (V F (d + 1)) := by
          refine Finset.card_le_card_of_injOn emb (fun _ _ => Finset.mem_univ _) ?_
          intro v₁ hv₁ v₂ hv₂ hEq
          have h1 : v₁.val.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
            have hd1 := (Finset.mem_filter.mp hv₁).2
            exact lt_of_le_of_lt degree_le_natDegree (by rw [hd1]; exact_mod_cast Nat.lt_succ_self d)
          have h2 : v₂.val.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
            have hd2 := (Finset.mem_filter.mp hv₂).2
            exact lt_of_le_of_lt degree_le_natDegree (by rw [hd2]; exact_mod_cast Nat.lt_succ_self d)
          simp only [emb, dite_eq_left h1, dite_eq_left h2] at hEq
          exact Subtype.ext (Subtype.mk.inj hEq)
        exact hc.trans_eq (card_V F _)
      rw [hVpart]
      calc
        ∑ d ∈ range H, ∑ v ∈ Vd d, (Fiber A₂ v).card
          ≤ ∑ d ∈ range H, ∑ _v ∈ Vd d, q ^ (a + 2 * H - J - d) := by
            refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun v hv => ?_
            have hvd := (Finset.mem_filter.mp hv).2
            have hvne := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            rw [← hvd]
            exact hFiber_le A₂ v hvne
        _ = ∑ d ∈ range H, (Vd d).card * q ^ (a + 2 * H - J - d) := by
            refine Finset.sum_congr rfl fun d _ => by simp
        _ ≤ ∑ d ∈ range H, q ^ (d + 1) * q ^ (a + 2 * H - J - d) :=
            Finset.sum_le_sum fun d hd => Nat.mul_le_mul_right _ (hVd_card d hd)
        _ = ∑ _d ∈ range H, q * q ^ (a + 2 * H - J) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdH : d < H := mem_range.mp hd
            rw [← pow_add, show d + 1 + (a + 2 * H - J - d) = 1 + (a + 2 * H - J) by omega,
              pow_add, pow_one]
        _ = H * q * q ^ (a + 2 * H - J) := by simp [mul_assoc]
    rw [hK3part]
    calc
      ∑ A₂ : M F a, ∑ v ∈ (Finset.univ : Finset (V F H)).filter (· ≠ 0), (Fiber A₂ v).card
        ≤ ∑ _A₂ : M F a, H * q * q ^ (a + 2 * H - J) := Finset.sum_le_sum fun A₂ _ => hsum_v A₂
      _ = q ^ a * (H * q * q ^ (a + 2 * H - J)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_M]
      _ = H * q * q ^ (2 * a + 2 * H - J) := by
          rw [show q ^ a * (H * q * q ^ (a + 2 * H - J)) = H * q * (q ^ a * q ^ (a + 2 * H - J)) by ring,
            ← pow_add, show a + (a + 2 * H - J) = 2 * a + 2 * H - J by omega]
  have hKset : Kset.card ≤ (1 + H + H * q) * q ^ (2 * a + 2 * H - J) := by
    calc
      Kset.card ≤ K1.card + K2.card + K3.card := hKsplit
      _ ≤ q ^ (2 * a + 2 * H - J) + H * q ^ (2 * a + 2 * H - J) +
            H * q * q ^ (2 * a + 2 * H - J) :=
          Nat.add_le_add (Nat.add_le_add hK1 hK2) hK3
      _ = (1 + H + H * q) * q ^ (2 * a + 2 * H - J) := by ring
  -- Step 2: For fixed `(A₁, A₂, A₃, A₄, r₃, r₄)`, translate affine fiber to kernel `K(A₁, A₂)`.
  let FullSet :=
    (Finset.univ : Finset ((M F a × V F H) × (M F a × V F H) × (M F a × V F H) × (M F a × V F H))).filter
      (fun t => fourTupleNumerator t.1.1.val t.2.1.1.val t.2.2.1.1.val t.2.2.2.1.val
        t.1.2.val t.2.1.2.val t.2.2.1.2.val t.2.2.2.2.val ∈ V F (3 * a + H - J))
  let AffFiber (A₁ A₂ : M F a) (x₃ x₄ : M F a × V F H) : Finset (V F H × V F H) :=
    Finset.univ.filter fun r =>
      fourTupleNumerator A₁.val A₂.val x₃.1.val x₄.1.val r.1.val r.2.val x₃.2.val x₄.2.val
        ∈ V F (3 * a + H - J)
  let KerFiber (A₁ A₂ : M F a) : Finset (V F H × V F H) :=
    Finset.univ.filter fun r => r.1.val * A₂.val + r.2.val * A₁.val ∈ V F (a + H - J)
  have hAff_le_Ker : ∀ (A₁ A₂ : M F a) (x₃ x₄ : M F a × V F H),
      (AffFiber A₁ A₂ x₃ x₄).card ≤ (KerFiber A₁ A₂).card := by
    intro A₁ A₂ x₃ x₄
    by_cases hne : (AffFiber A₁ A₂ x₃ x₄).Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      have hr₀mem := (Finset.mem_filter.mp hr₀).2
      refine Finset.card_le_card_of_injOn (fun r => (r.1 - r₀.1, r.2 - r₀.2))
        (fun r hr => ?_) (fun r₁ _ r₂ _ hEq => ?_)
      · have hrmem := (Finset.mem_filter.mp hr).2
        have hdiff := (V F (3 * a + H - J)).sub_mem hrmem hr₀mem
        have hfac :
            fourTupleNumerator A₁.val A₂.val x₃.1.val x₄.1.val r.1.val r.2.val x₃.2.val x₄.2.val -
            fourTupleNumerator A₁.val A₂.val x₃.1.val x₄.1.val r₀.1.val r₀.2.val x₃.2.val x₄.2.val =
              (x₃.1.val * x₄.1.val) *
                ((r.1.val - r₀.1.val) * A₂.val + (r.2.val - r₀.2.val) * A₁.val) := by
          unfold fourTupleNumerator; ring
        rw [hfac] at hdiff
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Polynomial.mem_degreeLT.mpr ?_⟩
        change ((r.1.val - r₀.1.val) * A₂.val + (r.2.val - r₀.2.val) * A₁.val).degree < _
        by_cases hz : (r.1.val - r₀.1.val) * A₂.val + (r.2.val - r₀.2.val) * A₁.val = 0
        · simp [hz]
        · have h34m : (x₃.1.val * x₄.1.val).Monic := x₃.1.2.1.mul x₄.1.2.1
          have h34d : (x₃.1.val * x₄.1.val).natDegree = 2 * a := by
            rw [x₃.1.2.1.natDegree_mul x₄.1.2.1, x₃.1.2.2, x₄.1.2.2]; omega
          have hlt := Polynomial.mem_degreeLT.mp hdiff
          rw [degree_eq_natDegree (mul_ne_zero h34m.ne_zero hz),
            natDegree_mul h34m.ne_zero hz, h34d, Nat.cast_lt] at hlt
          rw [degree_eq_natDegree hz, Nat.cast_lt]
          omega
      · exact Prod.ext (sub_left_inj.mp (Prod.mk.inj hEq).1) (sub_left_inj.mp (Prod.mk.inj hEq).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hKerSum : (∑ p : M F a × M F a, (KerFiber p.1 p.2).card) = Kset.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1, x.2)) (fun x hx => ?_)
      (fun x _ y _ h => by
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl) (fun y hy => ?_)
    · obtain ⟨_, h2⟩ := Finset.mem_sigma.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
    · exact ⟨⟨y.1, y.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩, rfl⟩
  have hFullSum :
      FullSet.card =
        ∑ z : (M F a × M F a) × ((M F a × V F H) × (M F a × V F H)),
          (AffFiber z.1.1 z.1.2 z.2.1 z.2.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun t _ => ⟨((t.1.1, t.2.1.1), (t.2.2.1, t.2.2.2)), (t.1.2, t.2.1.2)⟩)
      (fun t ht => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩⟩)
      (fun t₁ _ t₂ _ hEq => by
        rcases t₁ with ⟨⟨a1, r1⟩, ⟨a2, r2⟩, x3, x4⟩
        rcases t₂ with ⟨⟨a1', r1'⟩, ⟨a2', r2'⟩, x3', x4'⟩
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hEq
        obtain ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩ := hEq
        rfl)
      (fun w hw => by
        rcases w with ⟨⟨⟨a1, a2⟩, ⟨x3, x4⟩⟩, ⟨r1, r2⟩⟩
        refine ⟨((a1, r1), (a2, r2), x3, x4), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hw).2).2⟩, rfl⟩)
  change FullSet.card ≤ _
  rw [hFullSum]
  calc
    ∑ z : (M F a × M F a) × ((M F a × V F H) × (M F a × V F H)),
        (AffFiber z.1.1 z.1.2 z.2.1 z.2.2).card
      ≤ ∑ z : (M F a × M F a) × ((M F a × V F H) × (M F a × V F H)),
          (KerFiber z.1.1 z.1.2).card :=
        Finset.sum_le_sum fun z _ => hAff_le_Ker z.1.1 z.1.2 z.2.1 z.2.2
    _ = Fintype.card ((M F a × V F H) × (M F a × V F H)) *
          ∑ p : M F a × M F a, (KerFiber p.1 p.2).card := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [Finset.sum_const]
    _ = q ^ (2 * a + 2 * H) * Kset.card := by
        rw [hKerSum]
        congr 1
        simp only [Fintype.card_prod, card_M, card_V, q, ← pow_add]
        congr 1; omega
    _ ≤ q ^ (2 * a + 2 * H) * ((1 + H + H * q) * q ^ (2 * a + 2 * H - J)) :=
        Nat.mul_le_mul_left _ hKset
    _ = (1 + H + H * q) * q ^ (4 * (a + H) - J) := by
        rw [show q ^ (2 * a + 2 * H) * ((1 + H + H * q) * q ^ (2 * a + 2 * H - J)) =
          (1 + H + H * q) * (q ^ (2 * a + 2 * H) * q ^ (2 * a + 2 * H - J)) by ring,
          ← pow_add]
        congr 2; omega

/-- Helper: normalized `lcm` of four monic polynomials via `Finset` prime-factor maximum. -/
def monicLcm4 (A₁ A₂ A₃ A₄ : F[X]) : F[X] :=
  let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
  ∏ p ∈ S, p ^ max (max ((normalizedFactors A₁).count p) ((normalizedFactors A₂).count p))
                   (max ((normalizedFactors A₃).count p) ((normalizedFactors A₄).count p))

theorem monicLcm4_props {A₁ A₂ A₃ A₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic) :
    (monicLcm4 A₁ A₂ A₃ A₄).Monic ∧
    (∀ p : F[X], (normalizedFactors (monicLcm4 A₁ A₂ A₃ A₄)).count p =
      max (max ((normalizedFactors A₁).count p) ((normalizedFactors A₂).count p))
          (max ((normalizedFactors A₃).count p) ((normalizedFactors A₄).count p))) ∧
    A₁ ∣ monicLcm4 A₁ A₂ A₃ A₄ ∧ A₂ ∣ monicLcm4 A₁ A₂ A₃ A₄ ∧
    A₃ ∣ monicLcm4 A₁ A₂ A₃ A₄ ∧ A₄ ∣ monicLcm4 A₁ A₂ A₃ A₄ := by
  have hprod_ne : A₁ * A₂ * A₃ * A₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero) h4.ne_zero
  let S := AsymmetricRough.factorSet (A₁ * A₂ * A₃ * A₄)
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hprod_ne).mp hp; ⟨h.2.1, h.1⟩
  obtain ⟨hLm, hLc⟩ := normalizedFactors_prod_prime_pow_count hS
    (fun p => max (max ((normalizedFactors A₁).count p) ((normalizedFactors A₂).count p))
                  (max ((normalizedFactors A₃).count p) ((normalizedFactors A₄).count p)))
  have hcnt : ∀ p : F[X], (normalizedFactors (monicLcm4 A₁ A₂ A₃ A₄)).count p =
      max (max ((normalizedFactors A₁).count p) ((normalizedFactors A₂).count p))
          (max ((normalizedFactors A₃).count p) ((normalizedFactors A₄).count p)) := by
    intro p
    change (normalizedFactors (∏ q ∈ S, _)).count p = _
    rw [hLc p]
    by_cases hp : p ∈ S
    · simp [hp]
    · simp only [hp, ite_false]
      have h0 : ∀ B : F[X], B.Monic → B ∣ A₁ * A₂ * A₃ * A₄ → (normalizedFactors B).count p = 0 := by
        intro B hBm hBd
        refine Multiset.count_eq_zero_of_notMem fun hm => hp ?_
        have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hBm.ne_zero hprod_ne).mp hBd
        exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle hm)
      rw [h0 A₁ h1 ⟨A₂ * A₃ * A₄, by ring⟩, h0 A₂ h2 ⟨A₁ * A₃ * A₄, by ring⟩,
        h0 A₃ h3 ⟨A₁ * A₂ * A₄, by ring⟩, h0 A₄ h4 ⟨A₁ * A₂ * A₃, by ring⟩]
      simp
  have hdvd : ∀ (B : F[X]), B.Monic →
      (∀ p, (normalizedFactors B).count p ≤ (normalizedFactors (monicLcm4 A₁ A₂ A₃ A₄)).count p) →
      B ∣ monicLcm4 A₁ A₂ A₃ A₄ := fun B hBm hle =>
    (dvd_iff_normalizedFactors_le_normalizedFactors hBm.ne_zero hLm.ne_zero).mpr
      (Multiset.le_iff_count.mpr hle)
  refine ⟨hLm, hcnt,
    hdvd A₁ h1 (fun p => by rw [hcnt]; exact le_trans (le_max_left _ _) (le_max_left _ _)),
    hdvd A₂ h2 (fun p => by rw [hcnt]; exact le_trans (le_max_right _ _) (le_max_left _ _)),
    hdvd A₃ h3 (fun p => by rw [hcnt]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
    hdvd A₄ h4 (fun p => by rw [hcnt]; exact le_trans (le_max_right _ _) (le_max_right _ _))⟩

/-- Key prime-power multiplicity lemma for reduced 4-tuple diagonal solutions:
if `r̄₁ (D / Ā₁) + r̄₂ (D / Ā₂) - r̄₃ (D / Ā₃) - r̄₄ (D / Ā₄) = 0` with `IsCoprime Ā_ν r̄_ν`,
then for EVERY monic irreducible `p`, the maximum `v_p(D) = max(v₁, v₂, v₃, v₄)` is achieved
by at least TWO indices (never a strict unique maximum). -/
theorem reduced_fourTuple_max_attained_twice {A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ : F[X]}
    (h1 : A₁.Monic) (h2 : A₂.Monic) (h3 : A₃.Monic) (h4 : A₄.Monic)
    (hc1 : IsCoprime A₁ r₁) (hc2 : IsCoprime A₂ r₂) (hc3 : IsCoprime A₃ r₃) (hc4 : IsCoprime A₄ r₄)
    (hzero : fourTupleNumerator A₁ A₂ A₃ A₄ r₁ r₂ r₃ r₄ = 0) (p : F[X]) :
    let v₁ := (normalizedFactors A₁).count p
    let v₂ := (normalizedFactors A₂).count p
    let v₃ := (normalizedFactors A₃).count p
    let v₄ := (normalizedFactors A₄).count p
    ¬ (v₁ > max v₂ (max v₃ v₄)) ∧ ¬ (v₂ > max v₁ (max v₃ v₄)) ∧
    ¬ (v₃ > max v₁ (max v₂ v₄)) ∧ ¬ (v₄ > max v₁ (max v₂ v₃)) := by
  have hsingle : ∀ (B₁ B₂ B₃ B₄ s₁ s₂ s₃ s₄ : F[X]),
      B₁.Monic → B₂.Monic → B₃.Monic → B₄.Monic → IsCoprime B₁ s₁ →
      (s₁ * B₂ * B₃ * B₄ + s₂ * B₁ * B₃ * B₄ + s₃ * B₁ * B₂ * B₄ + s₄ * B₁ * B₂ * B₃ = 0) →
      ¬ ((normalizedFactors B₁).count p >
          max ((normalizedFactors B₂).count p)
            (max ((normalizedFactors B₃).count p) ((normalizedFactors B₄).count p))) := by
    intro B₁ B₂ B₃ B₄ s₁ s₂ s₃ s₄ hm1 hm2 hm3 hm4 hcop hsum hgt
    let D := monicLcm4 B₁ B₂ B₃ B₄
    obtain ⟨hDm, hDc, hd1, hd2, hd3, hd4⟩ := monicLcm4_props hm1 hm2 hm3 hm4
    have hp_pos : 0 < (normalizedFactors B₁).count p := by omega
    have hp_mem : p ∈ normalizedFactors B₁ := Multiset.count_pos.mp hp_pos
    have hpfac := (Polynomial.mem_normalizedFactors_iff hm1.ne_zero).mp hp_mem
    have hpi : Irreducible p := hpfac.1
    have hpB1 : p ∣ B₁ := hpfac.2.2
    -- Divide `hsum` by `C = (B₁ B₂ B₃ B₄) / D`: write `D / B_k` explicitly via `mul_left_cancel₀`.
    have hsumD : s₁ * (D / B₁) + s₂ * (D / B₂) + s₃ * (D / B₃) + s₄ * (D / B₄) = 0 := by
      have hBne : B₁ * B₂ * B₃ * B₄ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hm1.ne_zero hm2.ne_zero) hm3.ne_zero) hm4.ne_zero
      apply mul_left_cancel₀ hBne
      rw [mul_zero]
      have e1 := EuclideanDomain.mul_div_cancel' hm1.ne_zero hd1
      have e2 := EuclideanDomain.mul_div_cancel' hm2.ne_zero hd2
      have e3 := EuclideanDomain.mul_div_cancel' hm3.ne_zero hd3
      have e4 := EuclideanDomain.mul_div_cancel' hm4.ne_zero hd4
      linear_combination (s₁ * B₂ * B₃ * B₄) * e1 + (s₂ * B₁ * B₃ * B₄) * e2 +
        (s₃ * B₁ * B₂ * B₄) * e3 + (s₄ * B₁ * B₂ * B₃) * e4 + D * hsum
    have hcnt_div : ∀ {B : F[X]}, B.Monic → B ∣ D →
        (normalizedFactors (D / B)).count p = (normalizedFactors D).count p - (normalizedFactors B).count p := by
      intro B hBm hBD
      have hmul := EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD
      have hqm : (D / B).Monic := hBm.of_mul_monic_left (hmul.symm ▸ hDm)
      have hnf := congrArg (Multiset.count p ∘ normalizedFactors) hmul
      simp only [Function.comp_apply, normalizedFactors_mul hBm.ne_zero hqm.ne_zero, Multiset.count_add] at hnf
      omega
    have hDcnt : (normalizedFactors D).count p = (normalizedFactors B₁).count p := by
      rw [hDc p]; omega
    have hpdvd_div : ∀ {B : F[X]}, B.Monic → B ∣ D → (normalizedFactors B).count p < (normalizedFactors D).count p →
        p ∣ D / B := by
      intro B hBm hBD hlt
      have hmul := EuclideanDomain.mul_div_cancel' hBm.ne_zero hBD
      have hqm : (D / B).Monic := hBm.of_mul_monic_left (hmul.symm ▸ hDm)
      have hpos : 0 < (normalizedFactors (D / B)).count p := by rw [hcnt_div hBm hBD]; omega
      exact ((Polynomial.mem_normalizedFactors_iff hqm.ne_zero).mp (Multiset.count_pos.mp hpos)).2.2
    have hp2 : p ∣ D / B₂ := hpdvd_div hm2 hd2 (by omega)
    have hp3 : p ∣ D / B₃ := hpdvd_div hm3 hd3 (by omega)
    have hp4 : p ∣ D / B₄ := hpdvd_div hm4 hd4 (by omega)
    have hp_s1 : p ∣ s₁ * (D / B₁) := by
      have hEq : s₁ * (D / B₁) = -(s₂ * (D / B₂) + s₃ * (D / B₃) + s₄ * (D / B₄)) := by
        linear_combination hsumD
      rw [hEq]
      exact dvd_neg.mpr (dvd_add (dvd_add (dvd_mul_of_dvd_right hp2 _) (dvd_mul_of_dvd_right hp3 _))
        (dvd_mul_of_dvd_right hp4 _))
    have hp_ndvd_DB1 : ¬ p ∣ D / B₁ := by
      intro hdvd
      have hmul := EuclideanDomain.mul_div_cancel' hm1.ne_zero hd1
      have hqm : (D / B₁).Monic := hm1.of_mul_monic_left (hmul.symm ▸ hDm)
      have hmem := (Polynomial.mem_normalizedFactors_iff hqm.ne_zero).mpr ⟨hpi, hpfac.2.1, hdvd⟩
      have hpos := Multiset.count_pos.mpr hmem
      rw [hcnt_div hm1 hd1, hDcnt, Nat.sub_self] at hpos
      omega
    rcases (irreducible_iff_prime.mp hpi).dvd_mul.mp hp_s1 with hps1 | hpDB1
    · exact hpi.not_isUnit (hcop.isUnit_of_dvd' hpB1 hps1)
    · exact hp_ndvd_DB1 hpDB1
  refine ⟨hsingle A₁ A₂ A₃ A₄ r₁ r₂ (-r₃) (-r₄) h1 h2 h3 h4 hc1 (by unfold fourTupleNumerator at hzero; linear_combination hzero),
    hsingle A₂ A₁ A₃ A₄ r₂ r₁ (-r₃) (-r₄) h2 h1 h3 h4 hc2 (by unfold fourTupleNumerator at hzero; linear_combination hzero),
    hsingle A₃ A₁ A₂ A₄ (-r₃) r₁ r₂ (-r₄) h3 h1 h2 h4 hc3.neg_right (by unfold fourTupleNumerator at hzero; linear_combination hzero),
    hsingle A₄ A₁ A₂ A₃ (-r₄) r₁ r₂ (-r₃) h4 h1 h2 h3 hc4.neg_right (by unfold fourTupleNumerator at hzero; linear_combination hzero)⟩

end Lemma25WeakReflection
end
end OddTwin.Char3Prop26Closure


end
