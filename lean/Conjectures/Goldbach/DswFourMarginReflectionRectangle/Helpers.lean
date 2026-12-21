import Mathlib
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Kloosterman.KloostermanWeilBound

/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT License (adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities Cslib.NumberTheory

namespace OddTwin.AsymmetricRough
noncomputable section
variable {F : Type*} [Field F]

/-- Distinct normalized prime factors of a nonzero polynomial. -/
def factorSet (f : F[X]) : Finset F[X] := (normalizedFactors f).toFinset

theorem mem_factorSet {f p : F[X]} (hf : f ≠ 0) :
    p ∈ factorSet f ↔ Irreducible p ∧ p.Monic ∧ p ∣ f := by
  exact Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hf)


/-- All the degree-limited monic primes form a finite set, with no
restriction on the degree or derivative of the affine shift. -/
def smallPrimes [Fintype F] (y : ℕ) : Finset F[X] :=
  ((univ : Finset (Σ d : Fin (y+1), M F d.val)).image
    (fun z => z.2.val)).filter Irreducible

theorem mem_smallPrimes [Fintype F] {p : F[X]} {y : ℕ} :
    p ∈ smallPrimes (F := F) y ↔ p.Monic ∧ Irreducible p ∧ p.natDegree ≤ y := by
  constructor
  · intro h
    obtain ⟨hmem, hI⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨d,A⟩,_,rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨A.2.1,hI,by rw [A.2.2]; exact Nat.le_of_lt_succ d.isLt⟩
  · rintro ⟨hM,hI,hD⟩
    let d : Fin (y+1) := ⟨p.natDegree,Nat.lt_succ_of_le hD⟩
    exact Finset.mem_filter.mpr ⟨
      Finset.mem_image.mpr ⟨⟨d,⟨p,hM,rfl⟩⟩,Finset.mem_univ _,rfl⟩,hI⟩

end
end OddTwin.AsymmetricRough

namespace OddTwin.Char3SingleRowAndReflection
noncomputable section
variable {F : Type*} [Field F]

theorem cauchy_schwarz_row_doubling {ι : Type*} (G : Finset ι) (w S : ι → ℂ) :
    ‖∑ i ∈ G, w i * S i‖ ^ 2 ≤ (∑ i ∈ G, ‖w i‖ ^ 2) * (∑ i ∈ G, ‖S i‖ ^ 2) := by
  have htri : ‖∑ i ∈ G, w i * S i‖ ≤ ∑ i ∈ G, ‖w i‖ * ‖S i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul])
  calc
    ‖∑ i ∈ G, w i * S i‖ ^ 2 ≤ (∑ i ∈ G, ‖w i‖ * ‖S i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ i ∈ G, ‖w i‖ ^ 2) * (∑ i ∈ G, ‖S i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq G (fun i => ‖w i‖) (fun i => ‖S i‖)


/-- Iterated `2^m`-th power row-doubling inequality (Jensen/Cauchy–Schwarz tower):
`(∑_{i ∈ G} f i) ^ (2^m) ≤ |G|^(2^m - 1) * ∑_{i ∈ G} (f i)^(2^m)` for nonnegative `f`. -/
theorem pow_two_pow_sum_le_card_mul_sum_pow {ι : Type*} (G : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ G, 0 ≤ f i) (m : ℕ) :
    (∑ i ∈ G, f i) ^ (2 ^ m) ≤ (G.card : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ G, f i ^ (2 ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hnonneg : 0 ≤ ∑ i ∈ G, f i := Finset.sum_nonneg hf
    have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hcs : (∑ i ∈ G, f i ^ (2 ^ m)) ^ 2 ≤
        (G.card : ℝ) * ∑ i ∈ G, (f i ^ (2 ^ m)) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) (fun i => f i ^ (2 ^ m))
    calc
      (∑ i ∈ G, f i) ^ (2 ^ (m + 1))
          = ((∑ i ∈ G, f i) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ ((G.card : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ G, f i ^ (2 ^ m)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg hnonneg _) ih 2
      _ = ((G.card : ℝ) ^ (2 ^ m - 1)) ^ 2 * (∑ i ∈ G, f i ^ (2 ^ m)) ^ 2 := mul_pow _ _ 2
      _ ≤ ((G.card : ℝ) ^ (2 ^ m - 1)) ^ 2 * ((G.card : ℝ) * ∑ i ∈ G, (f i ^ (2 ^ m)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (G.card : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ i ∈ G, f i ^ (2 ^ (m + 1)) := by
          have hexp : (2 ^ m - 1) * 2 + 1 = 2 ^ (m + 1) - 1 := by
            rw [pow_succ]; omega
          rw [← pow_mul, ← mul_assoc, ← pow_succ, hexp]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_mul, ← pow_succ]

section Prop26ReflectionEngine
section FourthMomentAPDispersion
variable {F : Type*} [Field F] [Fintype F]

/-- Pointwise norm identification between `reflectionInner` and `apCentered` via
`ExactIdentities.reflectionInner_eq_scaled_apCentered`. -/
theorem norm_reflectionInner_eq_pow_mul_apCentered {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (Q : M F R₀) (w : F[X]) (α : M F a → ℂ)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H)
    (hw : w.degree < Q.val.degree) (hwQ : IsCoprime w Q.val) :
    ‖reflectionInner H ψ Q w α‖ = (Fintype.card F : ℝ) ^ H * ‖apCentered H Q w α‖ := by
  rw [reflectionInner_eq_scaled_apCentered ψ hψ Q w α hHa hHR hH hw hwQ,
    norm_mul, norm_pow, Complex.norm_natCast]

/-- **Fourth-Moment AP Dispersion Inequality**:
Combines `ExactIdentities.ap_fourth_moment_identity` with two applications of Cauchy–Schwarz
(`pow_two_pow_sum_le_card_mul_sum_pow` at `m = 2`) to bound the `L¹` average of centered AP counts
`apCentered H Q w α` over all monic moduli `Q ∈ M F R₀` and unit residues `w ∈ (V F R₀)ˣ` by the
fourth-moment kernel `reflectionKernelAtZero H ψ α`. -/
theorem apCentered_sum_pow_four_le_reflectionKernel {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    let U : M F R₀ → Finset (V F R₀) :=
      fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
    let P : Finset (M F R₀ × V F R₀) :=
      Finset.univ.sigma U |>.map ⟨fun x => (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        cases h; rfl⟩
    (∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖) ^ 4 ≤
      (P.card : ℝ) ^ 3 * ((Fintype.card F : ℝ) ^ (4 * a + R₀) *
        reflectionKernelAtZero (R₀ := R₀) H ψ α) := by
  dsimp only
  let U : M F R₀ → Finset (V F R₀) :=
    fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
  let e : (Σ _ : M F R₀, V F R₀) ↪ M F R₀ × V F R₀ :=
    ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  let P : Finset (M F R₀ × V F R₀) := (Finset.univ.sigma U).map e
  have hsum_eq :
      (∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖) =
        ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ := by
    dsimp only [P]
    rw [Finset.sum_map, Finset.sum_sigma]
    rfl
  have hsum4_eq :
      (∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖ ^ 4) =
        ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4 := by
    dsimp only [P]
    rw [Finset.sum_map, Finset.sum_sigma]
    rfl
  have hpow4 : (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖) ^ 4 ≤
      (P.card : ℝ) ^ 3 * ∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4 := by
    simpa using pow_two_pow_sum_le_card_mul_sum_pow P
      (fun p => ‖apCentered H p.1 p.2.val α‖) (fun _ _ => norm_nonneg _) 2
  have hident := ap_fourth_moment_identity (F := F) (a := a) (R₀ := R₀) (H := H)
    ψ hψ α hHa hHR hH
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (4 * a + R₀) := by positivity
  have hmul : (Fintype.card F : ℝ) ^ (4 * a + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α =
      ∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖ ^ 4 := by
    rw [hident, ← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
  rw [hsum_eq, hmul, hsum4_eq]
  exact hpow4

end FourthMomentAPDispersion

section KloostermanWeilEngine
variable {F : Type*} [Field F] [Fintype F]

/-- **Unconditional Residue-Field Weil Kloosterman Bound**:
For any monic irreducible polynomial `P ∈ F[X]`, nontrivial additive character
`ψ : AddChar (AdjoinRoot P) ℂ`, and `(a, b) ≠ (0, 0)` in `AdjoinRoot P`,
`‖kloostermanSum ψ a b‖ ≤ 2 * √(q ^ deg P)`. -/
theorem residue_kloosterman_weil_bound {P : F[X]} [Fact (Irreducible P)]
    [Fintype (AdjoinRoot P)] [DecidableEq (AdjoinRoot P)] (hPm : P.Monic)
    {ψ : AddChar (AdjoinRoot P) ℂ} (hψ : ψ ≠ 1)
    {a b : AdjoinRoot P} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) := by
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree := by
    let _ : Module.Finite F (AdjoinRoot P) := hPm.finite_adjoinRoot
    rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot P)]
    congr 1
    exact finrank_quotient_span_eq_natDegree
  have hweil := (norm_kloostermanSum_le_two_mul_sqrt (AdjoinRoot P) hψ hab).1
  rw [hcard, Nat.cast_pow] at hweil
  exact hweil

/-- **Unconditional Squarefree Product Kloosterman Bound (`2^{ω(Q)} q^{deg(Q)/2}`)**:
For any finite family `S` of monic irreducible polynomials `P ∈ S` equipped with nontrivial local
additive characters `ψ P` and nonzero local frequencies `(a P, b P) ≠ (0, 0)`, the product of the
local Kloosterman sums satisfies Weil's multiplicative square-root bound
`2 ^ S.card * √(q ^ ∑_{P ∈ S} deg P)`. -/
theorem squarefree_product_kloosterman_weil_bound [DecidableEq F[X]]
    (S : Finset F[X]) (Kval : F[X] → ℂ)
    (hK : ∀ P ∈ S, ‖Kval P‖ ≤ 2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree)) :
    ‖∏ P ∈ S, Kval P‖ ≤
      (2 : ℝ) ^ S.card * Real.sqrt ((Fintype.card F : ℝ) ^ (∑ P ∈ S, P.natDegree)) := by
  rw [norm_prod]
  calc
    ∏ P ∈ S, ‖Kval P‖
        ≤ ∏ P ∈ S, (2 * Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree)) := by
          gcongr with P hP
          exact hK P hP
    _ = (∏ _P ∈ S, (2 : ℝ)) * ∏ P ∈ S, Real.sqrt ((Fintype.card F : ℝ) ^ P.natDegree) :=
          Finset.prod_mul_distrib
    _ = (2 : ℝ) ^ S.card * Real.sqrt (∏ P ∈ S, (Fintype.card F : ℝ) ^ P.natDegree) := by
          rw [Finset.prod_const, Real.sqrt_prod S (fun P _ => by positivity)]
    _ = (2 : ℝ) ^ S.card * Real.sqrt ((Fintype.card F : ℝ) ^ (∑ P ∈ S, P.natDegree)) := by
          rw [Finset.prod_pow_eq_pow_sum]
end KloostermanWeilEngine
end Prop26ReflectionEngine

end
end OddTwin.Char3SingleRowAndReflection

