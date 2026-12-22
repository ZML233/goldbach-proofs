import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A010MarkedArithmetic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A012StepDrop
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A013Vertical

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.StepDrop.LinCoeff
/-! # Exact coefficients of the inverse progression pullback -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace ArrayChowla.StepDrop

theorem unit_single (α : Unit →₀ ℕ) : Finsupp.single () (α ()) = α := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem unit_scale (H : ℝ) (α : Unit →₀ ℕ) : monomialScale (fun _ => H) α = H ^ α () := by
  conv_lhs => rw [← unit_single α]
  rw [monomialScale, Finsupp.prod_single_index (by simp)]

open MvPolynomial in
theorem lin_coeff (a b : ℚ) (n : ℕ) (α : Unit →₀ ℕ) :
    ((lin a b ()) ^ n).coeff α = b ^ α () * a ^ (n-α ()) * (n.choose (α ()) : ℚ) := by
  have h (k : ℕ) :
      (((C b * X () : MvPolynomial Unit ℚ)^k * C a ^ (n-k) * (n.choose k : MvPolynomial Unit ℚ))).coeff α =
        (b^k * a^(n-k) * (n.choose k : ℚ)) * (if Finsupp.single () k = α then 1 else 0) := by
    rw [show ((C b * X () : MvPolynomial Unit ℚ)^k * C a ^ (n-k) * (n.choose k : MvPolynomial Unit ℚ)) =
       C (b^k * a^(n-k) * (n.choose k : ℚ)) * X () ^ k by
         rw [mul_pow, map_mul, map_mul, map_pow, map_pow, map_natCast]; ring,
      coeff_C_mul, coeff_X_pow]
  rw [lin, add_comm, add_pow, coeff_sum, Finset.sum_eq_single (α ())]
  · rw [h, ite_eq_left (unit_single α), mul_one]
  · intro k _ hk
    have hn : Finsupp.single () k ≠ α := by
      intro e
      exact hk (by simpa using DFunLike.congr_fun e ())
    rw [h, ite_eq_right hn, mul_zero]
  · intro hn
    have hlt : n < α () := Nat.lt_of_succ_le (le_of_not_gt (mt Finset.mem_range.mpr hn))
    rw [h, Nat.choose_eq_zero_of_lt hlt]
    simp

def backCoeff (a : ℤ) (q n k : ℕ) : ℚ :=
  ((-a : ℚ)^(n-k) * (n.choose k : ℚ)) / (q:ℚ)^n

theorem inv_lin_coeff (a : ℤ) (q n : ℕ) (α : Unit →₀ ℕ) :
    ((lin (-(a:ℚ)/q) (q:ℚ)⁻¹ ()) ^ n).coeff α = backCoeff a q n (α ()) := by
  rw [lin_coeff,backCoeff]
  by_cases hk : α () ≤ n
  · rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← inv_pow]
    conv_rhs => rhs; rw [← Nat.add_sub_of_le hk, pow_add]
    ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
    simp

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration M s)

theorem back_coefficients (a : ℤ) (q : ℕ) (p : PolyGroup F) (α : Unit →₀ ℕ) :
    coefficients ((pull F (-(a:ℚ)/q) (q:ℚ)⁻¹ p).coord : VectorPolynomial Unit ℚ M) α =
    ∑ j : Fin (s+1), backCoeff a q j.val (α ()) •
      coefficients (p.coord : VectorPolynomial Unit ℚ M) (Finsupp.single () j.val) := by
  rw [pull_log]
  have hp : DegreeLE wt s (p.coord : VectorPolynomial Unit ℚ M) :=
    ((F.polynomialOrbitCoordinates wt).symm p).degreeLE
  conv_lhs => rw [ArrayChowla.OrbitNet.univariate_sum _ hp]
  simp only [map_sum, Finsupp.finsetSum_apply, coefficients_substitute_monomial,
    ← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.aeval_X, inv_lin_coeff]

theorem back_integer (a : ℤ) (q n k s : ℕ) (hq : 0 < q) (hn : n ≤ s) :
    (q:ℝ)^s * (backCoeff a q n k : ℝ) =
      (((q:ℤ)^(s-n) * (-a)^(n-k) * (n.choose k : ℤ) : ℤ) : ℝ) := by
  unfold backCoeff
  push_cast
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hn, pow_add]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  field_simp

theorem back_estimate (a : ℤ) (q n k s : ℕ) (hq : 0 < q) (hn : n ≤ s)
    (H B M v : ℝ) (hH : 0 < H) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (ha : |(a:ℝ)| ≤ B*H) (hv : |v| ≤ M / H^n) :
    |(backCoeff a q n k : ℝ) * v| ≤ ((B * 2)^s * M) / H^k := by
  have hB0 : 0 < B := by linarith
  by_cases hk : k ≤ n
  · have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have hb : |(backCoeff a q n k : ℝ)| ≤ H^(n-k) * (B*2)^s := by
      unfold backCoeff
      push_cast
      rw [abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast, abs_pow, Nat.abs_cast]
      refine le_trans (div_le_self (by positivity) (one_le_pow₀ hq')) ?_
      calc
        _ ≤ (B*H)^(n-k) * (2:ℝ)^n := by
          apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) _ (by positivity) (by positivity)
          exact_mod_cast Nat.choose_le_two_pow n k
        _ = H^(n-k) * (B^(n-k) * (2:ℝ)^n) := by rw [mul_pow]; ring
        _ ≤ H^(n-k) * (B*2)^s := by
          rw [mul_pow]
          gcongr <;> first | omega | norm_num
    rw [abs_mul]
    refine (mul_le_mul hb hv (abs_nonneg _) (by positivity)).trans ?_
    have hpow : H^n = H^(n-k)*H^k := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hpow]
    exact le_of_eq (by field_simp)
  · have hzero : backCoeff a q n k = 0 := by
      unfold backCoeff
      rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
      simp
    rw [hzero, Rat.cast_zero, zero_mul, abs_zero]
    positivity

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.PullBound
/-! # Grid denominators and slow factors on a progression -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L)

theorem back_grid (a : ℤ) (q : ℕ) (hq : 0 < q) (m : ℕ)
    (p : PolyGroup F.realification) (hp : F.PolynomialRationalGrid e wt m p) :
    F.PolynomialRationalGrid e wt (q^s*m)
      (pull F.realification (-(a:ℚ)/q) (q:ℚ)⁻¹ p) := by
  obtain ⟨z,hz⟩ := hp
  refine ⟨fun t => ∑ j : Fin (s+1), (q:ℤ)^(s-j.val)*(-a)^(j.val-t.1 ())*
    (j.val.choose (t.1 ()) : ℤ) * z (Finsupp.single () j.val,t.2), ?_⟩
  funext t
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, back_coefficients,
    map_sum, Finsupp.finsetSum_apply, map_rat_smul, Finsupp.smul_apply, Rat.smul_def,
    Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun hz (Finsupp.single () j.val,t.2)
  simp only [Pi.smul_apply,smul_eq_mul] at h
  rw [Int.cast_mul, h, ← back_integer a q j.val (t.1 ()) s hq (Nat.le_of_lt_succ j.isLt)]
  ring

theorem back_slow (a : ℤ) (q : ℕ) (hq : 0 < q)
    (H B M : ℝ) (hH : 0 < H) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (ha : |(a:ℝ)| ≤ B*H) (p : PolyGroup F.realification)
    (hp : F.PolynomialSlowBound e wt (fun _ => H) M p) :
    F.PolynomialSlowBound e wt (fun _ => H) ((s+1:ℝ) * ((B*2)^s * M))
      (pull F.realification (-(a:ℚ)/q) (q:ℚ)⁻¹ p) := by
  intro α i
  simp only [unit_scale, back_coefficients, map_sum, Finsupp.finsetSum_apply,
    map_rat_smul, Finsupp.smul_apply, Rat.smul_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (s+1), ((B*2)^s*M) / H^(α ()) := by
      apply Finset.sum_le_sum
      intro j _
      apply back_estimate a q j.val (α ()) s hq (Nat.le_of_lt_succ j.isLt) H B M _ hH hB hM ha
      simpa only [unit_scale, Finsupp.single_eq_same] using hp (Finsupp.single () j.val) i
    _ = _ := by simp [mul_div_assoc]

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Progression
/-! # Transport the subgroup criterion from intervals to progressions -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

theorem growth {a : ℕ} (ha : 2 ≤ a) {p : ℝ} (hp : 0 ≤ p) : p ≤ (p+a)^a := by
  have ha' : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  exact (le_add_of_nonneg_right (Nat.cast_nonneg a)).trans
    (le_self_pow₀ (by linarith) (by omega))

theorem compose (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ((p+a)^a+b)^b ≤ (p+C)^C := by
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C a)^a + Polynomial.C b)^b)
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [Polynomial.eval₂_pow] using h p hp

theorem affine_budget (s c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (s+1:ℝ) * ((p+c)^c+2) ≤ (p+C)^C := by
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.C s + 1) * ((Polynomial.X + Polynomial.C c)^c + 2))
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [Polynomial.eval₂_pow] using h p hp

theorem affine_slow_cost (s : ℕ) (p : ℝ) :
    (s+1:ℝ) * ((Real.exp p * 2)^s * Real.exp p) ≤
      Real.exp ((s+1:ℝ)*(p+2)) := by
  calc
    _ ≤ Real.exp s * ((Real.exp p * Real.exp 1)^s * Real.exp p) := by
      have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hs := Real.add_one_le_exp s
      gcongr
    _ = Real.exp (s + (s*(p+1) + p)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem Small.mono {K : LieSubalgebra ℚ L} {p r : ℝ}
    (h : Small D K p) (hpr : p ≤ r) : Small D K r := by
  obtain ⟨v,hv,hh⟩ := h
  exact ⟨v,hv,fun i j => (hh i j).trans hpr⟩

theorem Split.mono {g : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    {p r H : ℝ} (h : Split D g K H p) (hH : 0 < H) (hpr : p ≤ r) : Split D g K H r := by
  obtain ⟨E,b,R,m,he,hE,hm,hm',hR,hb⟩ := h
  have hr := Real.exp_le_exp.mpr hpr
  exact ⟨E,b,R,m,he,D.filtration.polynomialSlowBound_mono D.basis wt (fun _ => H)
    (fun _ => hH) hr E hE, hm, hm'.trans hr, hR, hb⟩

theorem Split.back {g : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    {a : ℤ} {q : ℕ} (ha : |(a:ℝ)| ≤ Real.exp p * H) (hq : 0 < q)
    (hq' : (q:ℝ) ≤ Real.exp p) (h : Split D (pull D.filtration.realification a q g) K H p) :
    Split D g K H ((s+1:ℝ)*(p+2)) := by
  obtain ⟨E,b,R,m,he,hE,hm,hm',hR,hb⟩ := h
  let f := pull D.filtration.realification (-(a:ℚ)/q) (q:ℚ)⁻¹
  refine ⟨f E, f b, f R, q^s*m, pull_factorization _ _ _ (by positivity) _ _ _ _ he, ?_,
    by positivity, ?_, back_grid _ _ a q hq _ _ hR, ?_⟩
  · exact D.filtration.polynomialSlowBound_mono D.basis wt (fun _ => H) (fun _ => hH)
      (affine_slow_cost s p) _ (back_slow _ _ a q hq H (Real.exp p) (Real.exp p)
        hH (Real.one_le_exp hp) (Real.exp_pos p).le ha E hE)
  · rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ s * Real.exp p := by gcongr
      _ = Real.exp (s*p+p) := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) s])
  · exact pull_mem _ _ _ _ ((realificationLieSubalgebra K).toSubmodule.restrictScalars ℚ) hb

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem Conclusion.mono {T : D.Niltest wt} {p r H : ℝ} (h : Conclusion D T H p)
    (hH : 0 < H) (hpr : p ≤ r) : Conclusion D T H r := by
  obtain ⟨K,hK,hz,hg⟩ := h
  exact ⟨K,hK.mono D hpr,hz,hg.mono D hH hpr⟩

def restrict (T : D.Niltest wt) (a : ℤ) (q : ℕ) : D.Niltest wt :=
  { T with
    orbit := (D.filtration.realification.polynomialOrbitCoordinates wt).symm
      (pull D.filtration.realification a q (traj D T)) }

theorem restrict_eval (T : D.Niltest wt) (a : ℤ) (q : ℕ) (t : ℤ) :
    (restrict D T a q).eval (fun _ => t) = T.eval (fun _ => a + q*t) := by
  exact congrArg (fun z => T.observable (QuotientGroup.mk z))
    (pull_eval D.filtration.realification a q (traj D T) t)

universe u

def Centered (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
    Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H →
    Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
    Conclusion D T H ((p+C)^C)

theorem of_centered {c : ℕ} (hc : 2 ≤ c) (h : Centered.{u} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  obtain ⟨C,hC,hcost⟩ := affine_budget s c
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T a q n p H hp hT hH ha hq hq' hn hn' hB
  have hp' : 0 ≤ p := by linarith
  let r := (p+c)^c
  have hpr : p ≤ r := growth hc hp'
  have hr : 0 ≤ r := hp'.trans hpr
  have hrC : r ≤ (s+1:ℝ)*(r+2) := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hrr := hrC.trans (hcost p hp')
  have hH' : 0 < H := (Real.exp_pos _).trans_le hH
  have hB' : Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, (restrict D T a q).eval (fun _ => i)‖ := by
    simp only [restrict_eval]
    exact hB
  obtain ⟨K,hK,hz,hg⟩ := h D w hw (restrict D T a q) n p H hp hT
    ((Real.exp_le_exp.mpr hrr).trans hH) hn hn' hB'
  have hae := ha.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  have hqe := hq'.trans (Real.exp_le_exp.mpr hpr)
  have he : Split D (pull D.filtration.realification a q (traj D T)) K H r := hg
  exact ⟨K,hK.mono D hrr,hz,(he.back D hr hH' hae hq hqe).mono D hH' (hcost p hp')⟩

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Branch
/-! # Data of one drop in filtration length

A vertical component of the input observable is passed to a quotient
of a refiltered subgroup. The identities retain the full observable
on that subgroup and the exact group polynomial. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def Preserves (T U : D.Niltest wt) : Prop :=
  U.orbit = T.orbit ∧ ∀ (z : D.RealGroup) (c : ℂ),
    (∀ x, T.observable (z • x) = c * T.observable x) →
     ∀ x, U.observable (z • x) = c * U.observable x

theorem Preserves.transfer {T U : D.Niltest wt} (h : Preserves D T U)
    {H p : ℝ} (hU : Conclusion D U H p) : Conclusion D T H p := by
  obtain ⟨K,hK,hz,hg⟩ := hU
  refine ⟨K,hK,fun z hzm hc c hu => hz z hzm hc c (h.2 z c hu),?_⟩
  have he : traj D U = traj D T :=
    congrArg (D.filtration.realification.polynomialOrbitCoordinates wt) h.1
  rwa [he] at hg

structure Branch (T : D.Niltest wt) (H p : ℝ) where
  M : Type u
  [ring : LieRing M]
  [alg : LieAlgebra ℚ M]
  e : ℕ
  E : RationalFilteredNilmanifold M (s+1) e
  cost : E.GeometryComplexityLE p
  f : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [add : IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [smul : ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [hausdorff : T2Space (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  Q : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s+1)) s f
  top : Q.filtration = E.filtration.quotientTop
  w : Fin f → ℕ
  adapted : ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i})
  φ : M →ₗ⁅ℚ⁆ L
  filtered : Filtered E.filtration D.filtration φ.toLinearMap
  inj : Function.Injective (realificationLieHom φ)
  embedding : MatrixBound E D φ.toLinearMap p
  projection : MatrixBound E Q (topProjection E.filtration).toLinearMap p
  S : Q.Niltest wt
  complexity : S.ComplexityLE p
  a : ℤ
  q : ℕ
  n : ℕ
  shift : |(a:ℝ)| ≤ Real.exp p*H
  pos : 0 < q
  stride : (q:ℝ) ≤ Real.exp p
  lower : Real.exp (-p)*H ≤ n
  upper : (n:ℝ) ≤ Real.exp p*H
  bias : Bias Q S a q n p
  left : D.RealGroup
  right : D.RealGroup
  obs : ∀ x : E.RealGroup,
    S.observable (QuotientGroup.mk (groupMap Q E.filtration (topProjection E.filtration) x)) =
    T.observable (QuotientGroup.mk (left * groupMap D E.filtration φ x * right))
  Y : PolyGroup E.filtration.realification
  curve : traj Q S = push E.filtration Q.filtration (topProjection E.filtration)
    (by rw [top]; exact topProjection_filtered E.filtration) Y
  X : PolyGroup D.filtration.realification
  Z : PolyGroup D.filtration.realification
  outer : Outer D H p X Z
  exactness : X * push E.filtration D.filtration φ filtered Y * Z = traj D T

def Single (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
    Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H →
    Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
    ∃ U : D.Niltest wt, Preserves D T U ∧ Nonempty (Branch D U H ((p+C)^C))

instance instBranchRing {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    LieRing B.M := B.ring

instance instBranchAlg {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    LieAlgebra ℚ B.M := B.alg

instance instBranchTopology {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    TopologicalSpace (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.topology

instance instBranchAdd {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.add

instance instBranchSmul {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.smul

instance instBranchHausdorff {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    T2Space (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.hausdorff

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Close
/-! # Closing the subgroup criterion across one diagram -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.StepDrop

def closeCost (C : ℕ) (p : ℝ) : ℝ :=
  let q := (p+3)^5
  ((q+2)^4+2)^4 + (((q+3)^4+3)^4+C)^C

theorem close_budget (C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p → closeCost C p ≤ (p+A)^A := by
  let q : Polynomial ℕ := (Polynomial.X+3)^5
  obtain ⟨A,hA,h⟩ := exists_natPolynomial_eval_budget
    (((q+2)^4+2)^4 + (((q+3)^4+3)^4+Polynomial.C C)^C)
  exact ⟨A,hA,fun p hp => by simpa [closeCost,q,Polynomial.eval₂_pow] using h p hp⟩

universe u

variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e f : ℕ} (D : RationalFilteredNilmanifold L (s+1) d)
  (E : RationalFilteredNilmanifold M (s+1) e)
  (Q : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s+1)) s f)

theorem proj_filtered (hQ : Q.filtration = E.filtration.quotientTop) :
    Filtered E.filtration Q.filtration (topProjection E.filtration).toLinearMap := by
  rw [hQ]
  exact topProjection_filtered E.filtration

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [T2Space (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]

theorem close_diagram {C : ℕ} (hc : ProductLaw.{u} (s+1) C)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hQ : Q.GeometryComplexityLE p) (hQF : Q.filtration = E.filtration.quotientTop)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hi : Function.Injective (realificationLieHom φ)) (hhi : MatrixBound E D φ.toLinearMap p)
    (hπ : MatrixBound E Q (topProjection E.filtration).toLinearMap p)
    (T : D.Niltest wt) (S : Q.Niltest wt)
    (a b : D.RealGroup) (hobs : ∀ x : E.RealGroup,
       S.observable (QuotientGroup.mk (groupMap Q E.filtration (topProjection E.filtration) x)) =
       T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * b)))
    (y : PolyGroup E.filtration.realification)
    (hy : traj Q S = push E.filtration Q.filtration (topProjection E.filtration)
        (proj_filtered E Q hQF) y)
    (X Z : PolyGroup D.filtration.realification) (ho : Outer D H p X Z)
    (htraj : X * push E.filtration D.filtration φ hφ y * Z = traj D T)
    (hrec : Conclusion Q S H p) :
    Conclusion D T H (closeCost C p) := by
  let π := topProjection E.filtration
  obtain ⟨B,hB,hb⟩ := exists_section E Q π.toLinearMap (lieQuotientMap_surjective _) hp hQ.1 hπ
  have hbf : Filtered Q.filtration E.filtration B := by
    rw [hQF]
    exact topSection_filtered E.filtration B hB
  let r := (p+3)^5
  let u := (r+3)^4
  let v := (u+3)^4
  have hpr : p ≤ r := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hr := hp.trans hpr
  have hru : r ≤ u := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hpu := hpr.trans hru
  have hu := hp.trans hpu
  have huv : u ≤ v := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hpv := hpu.trans huv
  have hv := hp.trans hpv
  obtain ⟨K,hK,hz,hg⟩ := hrec
  refine ⟨through φ π K,?_,?_,?_⟩
  · have hsmall := Small.through D E Q hr (hE.1.trans hpr) (hQ.1.trans hpr)
      φ π B (hhi.mono E D hpr) hb hB (fun j => (E.layerBasis (Fin.last s).castSucc j : M))
      (top_span E) (fun i j => (hE.2.2.2 (Fin.last s).castSucc i j).trans hpr) K (hK.mono Q hpr)
    exact hsmall.mono D (le_add_of_nonneg_right (show 0 ≤ (v+C)^C by positivity))
  · exact avoids_through D E.filtration Q φ π hi (real_surjective π B hB) T S a b hobs K hz
  · rw [hy] at hg
    have hpre := split_preimage E Q π (proj_filtered E Q hQF) B hbf hB hr hH
      (hE.1.trans hpr) (hQ.1.trans hpr) hb y K (hg.mono Q hH hpr)
    have him := split_image E D φ hφ hu hH (hE.1.trans hpu) (hD.1.trans hpu)
      (hhi.mono E D hpu) _ _ hpre
    have hclose := split_outer D hc w hw hv hH (hD.mono D hpv) (ho.mono D hH hpv) him
    rw [htraj] at hclose
    exact hclose.mono D hH (le_add_of_nonneg_left (show 0 ≤ ((r+2)^4+2)^4 by positivity))

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Induction
/-! # Fixed-degree induction

All cost bounds are uniform in the dimension. Each invocation consumes
one filtration level. It never iterates according to the dimension of
a subgroup. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem Branch.close {b C : ℕ} (hb : 2 ≤ b) (ih : Criterion.{u} s b)
    (hm : ProductLaw.{u} (s+1) C) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {T : D.Niltest wt} {H p : ℝ}
    (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p) (hH : Real.exp ((p+b)^b) ≤ H)
    (B : Branch D T H p) : Conclusion D T H (closeCost C ((p+b)^b)) := by
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  have hg := growth hb hp'
  have hrec := ih B.Q B.w B.adapted B.S B.a B.q B.n p H hp B.complexity hH
    B.shift B.pos B.stride B.lower B.upper B.bias
  exact close_diagram D B.E B.Q hm w hw (hp'.trans hg) hH'
    (hD.mono D hg) (B.cost.mono B.E hg) (B.complexity.1.mono B.Q hg) B.top B.φ B.filtered
    B.inj (B.embedding.mono B.E D hg) (B.projection.mono B.E B.Q hg) T B.S
    B.left B.right B.obs B.Y B.curve B.X B.Z (B.outer.mono D hH' hg) B.exactness hrec

theorem step_budget (a b C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p →
      ((p+a)^a+b)^b ≤ (p+A)^A ∧ closeCost C (((p+a)^a+b)^b) ≤ (p+A)^A := by
  obtain ⟨D,hD,hclose⟩ := close_budget C
  let P : Polynomial ℕ := ((Polynomial.X + Polynomial.C a)^a + Polynomial.C b)^b
  obtain ⟨A,hA,h⟩ := exists_natPolynomial_eval_budget ((P+Polynomial.C D)^D)
  refine ⟨A,hA,?_⟩
  intro p hp
  let r := ((p+a)^a+b)^b
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcost : (r+D)^D ≤ (p+A)^A := by
    simpa [r,P,Polynomial.eval₂_pow] using h p hp
  exact ⟨(growth hD hr).trans hcost,(hclose r hr).trans hcost⟩

theorem step {a b : ℕ} (ha : 2 ≤ a) (hstep : Single.{u} s a)
    (hb : 2 ≤ b) (ih : Criterion.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} (s+1) C := by
  obtain ⟨C,_,hm⟩ := product_law.{u} (s+1)
  obtain ⟨A,hA,hcost⟩ := step_budget a b C
  apply of_centered hA
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hn' hB
  have hp' : 0 ≤ p := by linarith
  have hg := growth ha hp'
  obtain ⟨h₂,h₃⟩ := hcost p hp'
  have hH₂ := (Real.exp_le_exp.mpr h₂).trans hH
  have hH₁ := (Real.exp_le_exp.mpr (growth hb (hp'.trans hg))).trans hH₂
  obtain ⟨U,hU,⟨B⟩⟩ := hstep D w hw T n p H hp hT hH₁ hn hn' hB
  have hU' := B.close D hb ih hm w hw (hp.trans hg) (hT.1.mono D hg) hH₂
  exact (hU.transfer D hU').mono D ((Real.exp_pos _).trans_le hH) h₃

theorem criterion_of_single
    (h : ∀ n, ∃ C : ℕ, 2 ≤ C ∧ Single.{u} n C) (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  induction s with
  | zero => exact ⟨2,le_rfl,zero⟩
  | succ n ih =>
    obtain ⟨a,ha,hs⟩ := h n
    obtain ⟨b,hb,hi⟩ := ih
    exact step ha hs hb hi

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Frozen
/-! # Restriction of the observable to the intermediate group -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct NNReal

namespace ArrayChowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e : ℕ} (D : RationalFilteredNilmanifold L (s+1) d)
  (E : RationalFilteredNilmanifold M (s+1) e)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def TopInvariant (T : D.Niltest wt) (F : NilpotentLieFiltration M (s+1))
    (φ : M →ₗ⁅ℚ⁆ L) : Prop :=
  ∀ z ∈ F.realification.subgroup (s+1), ∀ x : D.Space,
    T.observable (groupMap D F φ z • x) = T.observable x

variable [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]

theorem frozen_test (T : D.Niltest wt) (Y : PolyGroup E.filtration.realification)
    (φ : M →ₗ⁅ℚ⁆ L) {p u : ℝ} (hu : 0 ≤ u)
    (hT : T.ComplexityLE p) (hE : E.GeometryComplexityLE p)
    (a r : D.RealGroup) (f : E.Space → D.Space)
    (hf : let := E.metricSpace
          let := D.metricSpace
          ∀ x y, dist (f x) (f y) ≤ Real.exp u * dist x y)
    (he : ∀ x, f (QuotientGroup.mk x) =
        QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) :
    ∃ U : E.Niltest wt, U.ComplexityLE (p+u) ∧ traj E U = Y ∧
      ∀ x, U.observable (QuotientGroup.mk x) =
        T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) := by
  let K : ℝ≥0 := ⟨Real.exp u, (Real.exp_pos u).le⟩
  let U : E.Niltest wt := {
    orbit := (E.filtration.realification.polynomialOrbitCoordinates wt).symm Y
    observable := T.observable ∘ f
    normBound := T.normBound
    lipBound := T.lipBound * K
    norm_le := fun x => T.norm_le (f x)
    lipschitz := by
      let := E.metricSpace
      let := D.metricSpace
      exact T.lipschitz.comp (LipschitzWith.of_dist_le_mul hf)
  }
  refine ⟨U,⟨hE.mono E (le_add_of_nonneg_right hu),?_⟩,rfl,?_⟩
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change 2 + (T.normBound:ℝ) + ((T.lipBound * K:ℝ≥0):ℝ) ≤ _
    rw [NNReal.coe_mul,Real.exp_add]
    have h := Real.one_le_exp hu
    change 2 + (T.normBound:ℝ) + (T.lipBound:ℝ) * Real.exp u ≤ _
    linarith [mul_le_mul_of_nonneg_right (T.observable_budget hT) (Real.exp_pos u).le,
      mul_le_mul_of_nonneg_left h T.normBound.coe_nonneg]
  · intro x
    exact congrArg T.observable (he x)

theorem frozen_invariant (T : D.Niltest wt) (U : E.Niltest wt)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hinv : TopInvariant D T E.filtration φ) (a r : D.RealGroup)
    (ho : ∀ x, U.observable (QuotientGroup.mk x) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) :
    ∀ z ∈ E.filtration.realification.subgroup (s+1), ∀ x : E.RealGroup,
      U.observable (QuotientGroup.mk (z*x)) = U.observable (QuotientGroup.mk x) := by
  intro z hz x
  have hcomm : Commute (groupMap D E.filtration φ z) a := by
    apply NilpotentLieBCHGroup.commute_of_lie_eq_zero
    have hz' : (groupMap D E.filtration φ z).coord ∈ D.filtration.realification.layer (s+1) :=
      hφ.baseChange E.filtration D.filtration (s+1) z.coord hz
    have ha : a.coord ∈ D.filtration.realification.layer 1 := by
      rw [D.filtration.realification.one_eq_top]
      exact Submodule.mem_top
    have hl := D.filtration.realification.lie_mem hz' ha
    rwa [D.filtration.realification.terminal,Submodule.mem_bot] at hl
  rw [ho,ho,map_mul,← mul_assoc,hcomm.eq.symm,mul_assoc _ a,mul_assoc]
  exact hinv z hz (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Sample
/-! # Interval averages and their frozen subprogressions -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped BigOperators TensorProduct

namespace ArrayChowla.StepDrop

def box (n : ℕ) := translatedIntegerBox (0 : Unit → ℤ) (fun _ => n)

theorem box_nonempty {n : ℕ} (hn : 0 < n) : (box n).Nonempty := by
  exact ⟨0,(mem_translatedIntegerBox _ _ _).mpr (fun i => by simp [hn])⟩

theorem box_mean (n : ℕ) (f : (Unit → ℤ) → ℂ) :
    (𝔼 x ∈ box n, f x) = 𝔼 i ∈ Finset.range n, f (fun _ => i) := by
  symm
  refine Finset.expect_bij (fun i _ _ => (i:ℤ)) ?_ (fun _ _ => rfl) ?_ ?_
  · intro i hi
    exact (mem_translatedIntegerBox _ _ _).mpr
      (fun _ => by simpa using Finset.mem_range.mp hi)
  · intro i _ j _ h
    exact_mod_cast congrFun h ()
  · intro x hx
    have hx' : 0 ≤ x () ∧ x () < n := by
      simpa using (mem_translatedIntegerBox _ _ _).mp hx ()
    refine ⟨(x ()).toNat,Finset.mem_range.mpr (by omega),?_⟩
    funext i
    cases i
    exact Int.toNat_of_nonneg hx'.1

/-- A short progression on which the value function has large mean.
The upper bounds refer to the original ambient scale. -/
def Hit (f : ℕ → ℂ) (H p : ℝ) : Prop :=
  ∃ a q n : ℕ, (a:ℝ) ≤ Real.exp p*H ∧ 0 < q ∧ (q:ℝ) ≤ Real.exp p ∧
    Real.exp (-p)*H ≤ n ∧ (n:ℝ) ≤ Real.exp p*H ∧
    Real.exp (-p) ≤ ‖𝔼 j ∈ Finset.range n, f (a+q*j)‖

theorem Hit.mono {f : ℕ → ℂ} {H p r : ℝ}
    (hf : Hit f H p) (hH : 0 < H) (hpr : p ≤ r) : Hit f H r := by
  obtain ⟨a,q,n,ha,hq,hq',hn,hn',h⟩ := hf
  have hv := Real.exp_le_exp.mpr hpr
  have hu := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have hs := mul_le_mul_of_nonneg_right hv hH.le
  exact ⟨a,q,n,ha.trans hs,hq,hq'.trans hv,
    (mul_le_mul_of_nonneg_right hu hH.le).trans hn,hn'.trans hs,hu.trans h⟩

variable {L M N : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N] {s d e f : ℕ} (D : RationalFilteredNilmanifold L (s+1) d)
  (E : RationalFilteredNilmanifold M (s+1) e) (Q : RationalFilteredNilmanifold N s f)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] N)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] N)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] N)] [T2Space (ℝ ⊗[ℚ] N)]

theorem freeze_hit (T : D.Niltest wt) (b : PolyGroup D.filtration.realification)
    {H p : ℝ} {ℓ : ℕ} (hℓ : (ℓ:ℝ) ≤ Real.exp p*H)
    (h : ArrayChowla.Freeze.Conclusion T b H ℓ (Real.exp p)) :
    ∃ a r : D.RealGroup, ArrayChowla.Freeze.Bounded D a (Real.exp p) ∧
      ArrayChowla.Freeze.Rational D r (Real.exp p) ∧
      Hit (ArrayChowla.Freeze.sample D T.observable b a r) H p := by
  obtain ⟨a,r,ha,_,hr,i,t,n,ht,ht',hn,hi,hlo,hb⟩ := h
  have hst : n-1 ≤ t*(n-1) := Nat.le_mul_of_pos_left _ ht
  refine ⟨a,r,ha,hr,i,t,n,(Nat.cast_le.mpr (show i ≤ ℓ by omega)).trans hℓ,ht,ht',?_,
    (Nat.cast_le.mpr (show n ≤ ℓ by omega)).trans hℓ,?_⟩
  · rwa [Real.exp_neg,mul_comm,← div_eq_mul_inv]
  · rwa [Real.exp_neg]

theorem sample_descends (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N)
    (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hψ : Filtered E.filtration Q.filtration ψ.toLinearMap)
    (T : D.Niltest wt) (S : Q.Niltest wt) (a r : D.RealGroup)
    (Y : PolyGroup E.filtration.realification)
    (ht : traj Q S = push E.filtration Q.filtration ψ hψ Y)
    (ho : ∀ x, S.observable (QuotientGroup.mk (groupMap Q E.filtration ψ x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) (i : ℕ) :
    S.eval (fun _ => i) = ArrayChowla.Freeze.sample D T.observable
      (push E.filtration D.filtration φ hφ Y) a r i := by
  change S.observable (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval wt
    (fun _ => (i:ℤ)) ((Q.filtration.realification.polynomialOrbitCoordinates wt).symm
      (traj Q S)))) = _
  rw [ht,push_eval]
  unfold ArrayChowla.Freeze.sample ArrayChowla.Freeze.valAt
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,push_eval]
  exact ho _

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Select
/-! # Selection of a vertical component without losing the central obstructions -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L (s+1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

theorem Refilter.weaken (B : Refilter D T H p) {r : ℝ} (hH : 0 < H) (hpr : p ≤ r) :
    Nonempty (Refilter D T H r) := by
  exact ⟨{
    M := B.M, e := B.e, E := B.E, cost := B.cost.mono B.E hpr
    φ := B.φ, filtered := B.filtered, inj := B.inj
    embedding := B.embedding.mono B.E D hpr, invariant := B.invariant
    Y := B.Y, X := B.X, Z := B.Z, κ := B.κ, lattice := B.lattice
    outer := B.outer.mono D hH hpr, exactness := B.exactness
  }⟩

/-- Precise vertical extraction statement used at the top of each stage. -/
def Vertical (C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt) {p : ℝ},
    0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
    Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
    ∃ (U : D.Niltest wt) (η : L →ₗ[ℚ] ℚ),
      U.orbit = T.orbit ∧ U.ComplexityLE ((p+C)^C) ∧
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p+C)^C) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        U.observable (z • x) =
          CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            U.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
        ∀ x, U.observable (z • x) = c*U.observable x) ∧
      Real.exp (-((p+C)^C)) ≤ ‖𝔼 x ∈ S, U.eval x‖

theorem select {a b : ℕ} (ha : 2 ≤ a) (hvert : Vertical.{u} a)
    (hb : 2 ≤ b) (hfactor : ArrayChowla.AdaptiveStep.Refiltration.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
      (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
      ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
      1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
      Real.exp (-p)*H ≤ n →
      Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
      ∃ U : D.Niltest wt, Preserves D T U ∧ U.ComplexityLE ((p+C)^C) ∧
        Real.exp (-((p+C)^C)) ≤ ‖𝔼 i ∈ Finset.range n, U.eval (fun _ => i)‖ ∧
        Nonempty (Refilter D U H ((p+C)^C)) := by
  obtain ⟨C,hC,hcost⟩ := compose a b
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hB
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  have hn' : 0 < n := by
    exact_mod_cast (mul_pos (Real.exp_pos _) hH').trans_le hn
  rw [← box_mean n T.eval] at hB
  obtain ⟨U,η,hU,hc,hη,ht,hpres,hbias⟩ := hvert D T hp' hT (box n) (box_nonempty hn') hB
  have hpr := growth ha hp'
  have hr := hp'.trans hpr
  have hcost' := hcost p hp'
  have hrC := (growth hb hr).trans hcost'
  have hn0 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpr)) hH'.le).trans hn
  obtain ⟨B⟩ := hfactor D w hw U η n ((p+a)^a) H (hp.trans hpr) hc hη ht
    ((Real.exp_le_exp.mpr hcost').trans hH) hn0 hbias
  rw [box_mean] at hbias
  exact ⟨U,⟨hU,hpres⟩,hc.mono hrC,(Real.exp_le_exp.mpr (neg_le_neg hrC)).trans hbias,
    B.weaken hH' hcost'⟩

end ArrayChowla.StepDrop
end
end

-- Chowla.AdaptiveStep.Reduction
/-! # Quantitative reduction to one refiltered nilsequence

The factorization theorem is used with one variable and one observable.
The top subspace of the resulting rational model acts trivially on the
observable, because it lies in the kernel of the vertical frequency. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace ArrayChowla.AdaptiveStep
open StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem invariance (T : D.Niltest wt)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (η : L →ₗ[ℚ] ℚ)
    (hvert : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup (s+1) →
      ∀ x, T.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          T.observable x)
    (hη : ∀ x ∈ piece D.filtration W (s+1), realifyFunctional η x = 0) :
    ∀ z : D.RealGroup, z.coord ∈ piece D.filtration W (s+1) →
      ∀ x : D.Space, T.observable (z • x) = T.observable x := by
  intro z hz x
  have hm : z ∈ D.filtration.realification.subgroup (s+1) :=
    Submodule.baseChange_mono ℝ (D.filtration.gradedRefiltrationLayer_le W (s+1)) hz
  rw [hvert z hm x, hη z.coord hz, AddCircle.coe_zero, CircleFourier.character_zero, one_mul]

theorem refilter_of_inputs (hfactor : Factorization.{u} (s+1)) (hmodel : Models.{u}) :
    ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C := by
  obtain ⟨a,ha,hfactor⟩ := hfactor
  obtain ⟨b,hb,hmodel⟩ := hmodel
  obtain ⟨C,hC,hbound⟩ := compose a b
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T η n p H hp hT hη hvert hH hn hbias
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hH' : 0 < H := (Real.exp_pos _).trans_le hH
  have hn' : 0 < n := by
    exact_mod_cast (mul_pos (Real.exp_pos _) hH').trans_le hn
  let q := (p+a)^a
  have hpq : p ≤ q := growth ha hp'
  have hq := hp'.trans hpq
  have hc := hbound p hp'
  have hqC : q ≤ (p+C)^C := (growth hb hq).trans hc
  have hside : Real.exp q ≤ H := (Real.exp_le_exp.mpr hqC).trans hH
  have hone : (Fintype.card Unit : ℝ) ≤ p := by simpa using hp
  obtain ⟨W,v,m,κ,X,Y,Z,hv,_,hheight,hzero,hm,hm',hκ,he,hX,hZ,hY₀,_,hY,_⟩ :=
    hfactor D w hw T (fun _ : Unit => T) (fun _ => rfl) (fun _ => η)
      p hp' hT.1 hone hone (fun _ => hT) (fun _ => hη) (fun _ => hvert)
      (fun _ => 0) (fun _ _ => n) (fun _ _ => hn') (fun _ => hbias)
      (fun _ => H) (fun _ => hside) (fun _ _ => hn)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ q := by
    simpa only [Fintype.card_fin] using hT.1.1.trans hpq
  obtain ⟨E,hE,_,hcost,hemb⟩ := hmodel D w hw W v hv hq (hT.1.mono D hpq) hd hheight
  have houter : Outer D H q X Z := ⟨hX,m,hm,hm',hZ⟩
  exact assemble D T W E hE (hcost.mono E hc) (fun i j => (hemb i j).trans hc)
    (invariance D T W η hvert (hzero ())) X Y Z κ hκ (houter.mono D hH' hqC)
    hY₀ hY he

end ArrayChowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Refilter
/-! # Refiltration of one biased vertical test -/

noncomputable section

open OAI.Erdos3

namespace ArrayChowla.AdaptiveStep

universe u

theorem refilter (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C :=
  refilter_of_inputs
    (exists_lattice_normalized_niltest_factorization (s+1) (Nat.succ_pos s))
    RationalFilteredNilmanifold.exists_controlled_refiltration_model

end ArrayChowla.AdaptiveStep
end

-- Chowla.Freeze.Transfer
/-! # Retaining an arbitrary weighted signal during freezing -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct NNReal BigOperators

namespace ArrayChowla.Freeze

theorem limits (a b c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∃ B : ℝ, 1 ≤ B ∧ Real.exp p ≤ B ∧
        Real.exp p * Real.exp ((p+a)^a) ≤ B ∧
        Real.exp ((p+a)^a) ≤ B ∧ Real.exp ((p+b)^b) ≤ B ∧
        Real.exp ((p+c)^c) ≤ B ∧ 8*B^4 ≤ Real.exp ((p+C)^C) := by
  let X : Polynomial ℕ := Polynomial.X
  let U := X+(X+Polynomial.C a)^a+(X+Polynomial.C b)^b+(X+Polynomial.C c)^c
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (8+4*U)
  refine ⟨C,hC,fun p hp => ?_⟩
  let u := p+(p+a)^a+(p+b)^b+(p+c)^c
  have ha : 0 ≤ (p+a)^a := by positivity
  have hb : 0 ≤ (p+b)^b := by positivity
  have hc : 0 ≤ (p+c)^c := by positivity
  have hs : 8+4*u ≤ (p+C)^C := by
    simpa [U,X,u,Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨Real.exp u,Real.one_le_exp (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),?_,
    Real.exp_le_exp.mpr (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),?_⟩
  · rw [← Real.exp_add,Real.exp_le_exp]
    unfold u
    linarith
  have h8 : 8 ≤ Real.exp 8 := by linarith [Real.add_one_le_exp 8]
  refine (mul_le_mul_of_nonneg_right h8 (pow_nonneg (Real.exp_pos u).le 4)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by norm_num; exact hs)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

lemma dist_change (a a₀ b r r₀ : D.RealGroup)
    (hr : (QuotientGroup.mk r : D.Space) = QuotientGroup.mk r₀) :
    let := D.metricSpace
    let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    dist (QuotientGroup.mk (a * b * r) : D.Space)
      (QuotientGroup.mk (a₀ * b * r₀)) ≤ dist a a₀ := by
  let := D.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have he := congrArg (fun x : D.Space => (a*b) • x) hr
  change (QuotientGroup.mk (a*b*r) : D.Space) = QuotientGroup.mk (a*b*r₀) at he
  rw [he,mul_assoc,mul_assoc]
  let y : D.Space := QuotientGroup.mk (b*r₀)
  have hL : LipschitzWith 1 (fun z : D.RealGroup => z • y) :=
    quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ) D.realLattice
      D.realLattice_closed_discrete.1 y
  change dist (a • y) (a₀ • y) ≤ dist a a₀
  simpa only [NNReal.coe_one,one_mul] using hL.dist_le_mul a a₀

variable {D} {H B V : ℝ} {ℓ t : ℕ}

theorem weighted_of_bounds (T : D.Niltest wt) (E b R : Poly D) (w : ℕ → ℂ)
    (hw : ∀ i < ℓ, ‖w i‖ ≤ 1)
    (hfac : ∀ i < ℓ, T.eval (fun _ => i) =
      sample D T.observable b (valAt D i E) (valAt D i R) i)
    (hB : 1 ≤ B) (hV : 8*B^4 ≤ V) (hH : V ≤ H) (hℓ : H ≤ ℓ*B)
    (hsig : B⁻¹ ≤ ‖𝔼 j ∈ range ℓ, w j * T.eval (fun _ => j)‖)
    (ht : 0 < t) (htB : (t:ℝ) ≤ B)
    (hs : ∀ a < ℓ, Bounded D (valAt D a E) V)
    (hd : ∀ x < ℓ, ∀ y < ℓ, ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ ℓ*δ →
      let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      (T.lipBound:ℝ)*dist (valAt D x E) (valAt D y E) ≤ B*δ)
    (hr : ∀ a < ℓ, ∃ r : D.RealGroup, Bounded D r V ∧ Rational D r V ∧
      ∀ j : ℕ, (QuotientGroup.mk (valAt D (a+t*j) R) : D.Space) = QuotientGroup.mk r) :
    Weighted D T.observable b H ℓ V w := by
  have h2 := big hB hV
  obtain ⟨a,n,h⟩ := exists_cell ht htB hB hV hH hℓ hsig
  obtain ⟨r,hbr,hqr,hper⟩ := hr a h.start
  refine ⟨valAt D a E,r,hs _ h.start,hbr,hqr,a,t,n,ht,
    htB.trans (by linarith),h.pos,h.last,h.long,h.retain hB h2 ?_⟩
  intro j hj
  let := D.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hj' := h.lt hj
  rw [hfac _ hj',← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw _ hj')).trans ?_
  rw [sample,sample,← dist_eq_norm]
  refine (T.lipschitz.dist_le_mul _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (dist_change D _ _ _ _ _ (hper j)) T.lipBound.coe_nonneg).trans
      (hd _ hj' _ h.start _ (by positivity) (h.distance hj))

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Cover
/-! # A common lattice for every right factor of one denominator

First shrink the target lattice to lie in every rational conjugate.
Then take a single controlled source cover for that target. Neither
choice uses the coefficients of an individual trajectory.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace ArrayChowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  {s d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L)

private def stable (q : ℕ) : Subgroup D.filtration.Group :=
  ⨅ z : {z : D.filtration.Group // D.basis.equivFun z.coord ∈ denominatorGrid q},
    D.lattice.map (MulAut.conj z.val).toMonoidHom

private lemma compatible {q : ℕ} (hq : 0 < q)
    (hb : B.lattice ≤ (stable D q).comap
      (mapOfSteps (hL := B.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) ι)) : Compatible B D ι q := by
  intro r hr x hx
  obtain ⟨z,hz,rfl⟩ := (realification_grid_iff
    (hnil := D.filtration.lowerCentralSeries_eq_bot) D.basis q hq r).mp hr
  obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hx
  let f := mapOfSteps (hL := B.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  have hm : f y ∈ stable D q := hb hy
  have hz' := Subgroup.mem_iInf.mp hm ⟨z,hz⟩
  obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp hz'
  have hv' : z⁻¹ * f y * z = v := by
    rw [← he]
    change z⁻¹ * (z*v*z⁻¹) * z = v
    group
  unfold incl
  rw [realificationMap_realificationHom_ofSteps,← map_inv,← map_mul,← map_mul]
  exact Subgroup.mem_map.mpr ⟨v,hv,congrArg realificationHom hv'.symm⟩

theorem exists_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      {d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ),
      0 ≤ p → B.GeometryComplexityLE p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (B.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ E : RationalFilteredNilmanifold K s e,
          E.filtration = B.filtration ∧ E.basis = B.basis ∧
          E.GeometryComplexityLE ((p+C)^C) ∧ Compatible E D ι q := by
  obtain ⟨a,_,hconj⟩ := exists_uniform_conjugated_inner_grid s
  obtain ⟨b,_,hsource⟩ := exists_intrinsic_source_cover
  let X : Polynomial ℕ := Polynomial.X
  let U := X+1+(X+1+Polynomial.C a)^a
  let W := U+(U+2)^2
  obtain ⟨C,hC,hbud⟩ := exists_natPolynomial_eval_budget ((W+Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro K L _ _ _ _ d e B D ι p hp hB hD hι q hq hqp
  have hpp : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have he1 := Real.exp_le_exp.mpr hpp
  obtain ⟨m,hm,hmb,hmg⟩ := hconj D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice D.grid q ⌈Real.exp p⌉₊ (p+1) D.grid_pos hq D.inner_grid (hp.trans hpp)
    (by simpa only [Fintype.card_fin] using hD.1.trans hpp)
    (ceil_exp_le_exp_add_one hp) (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    (hD.2.1.trans he1) (hqp.trans he1)
  have ht : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis (stable D q) := by
    intro x hx
    change (⟨D.basis.equivFun.symm x⟩ : D.filtration.Group) ∈ stable D q
    exact Subgroup.mem_iInf.mpr (fun z => hmg z.val z.property hx)
  let u := p+1+(p+1+a)^a
  have hpu : p ≤ u := hpp.trans (le_add_of_nonneg_right (by positivity))
  have hu := hp.trans hpu
  obtain ⟨Λ,hΛ,_,_,_,_,_,N,hN,hNb,hin,hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice (stable D q)
      D.grid m D.grid_pos hm D.inner_grid D.outer_grid ht hu
      (by simpa only [Fintype.card_fin] using hD.1.trans hpu)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpu))
      (hmb.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hp.trans hpp))))
  let w := u+(u+2)^2
  have hpw : p ≤ w := hpu.trans (le_add_of_nonneg_right (sq_nonneg _))
  let D' := D.withLattice Λ N hN hin hout
  have hD' : D'.GeometryComplexityLE w := D.withLattice_geometry Λ N hN hin hout hD hpw
    (hNb.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hu)))
  obtain ⟨Γ,_,_,_,_,_,k,hk,ki,ko,hE,hΓ⟩ :=
    hsource B D' ι (hp.trans hpw) (hB.mono B hpw) hD' (fun i j => (hι i j).trans hpw)
  let E := B.withLattice Γ k hk ki ko
  have htotal : (w+b)^b ≤ (p+C)^C := by
    simpa [X,W,U,u,w,Polynomial.eval₂_pow] using hbud p hp
  refine ⟨E,rfl,rfl,hE.mono E htotal,compatible E D ι hq ?_⟩
  exact fun _ hx => hΛ (hΓ hx)

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Period
/-! # A common period for rational right factors -/

noncomputable section

noncomputable section
open OAI.Erdos3

namespace ArrayChowla.Freeze
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d q : ℕ}
  (D : RationalFilteredNilmanifold L s d)

def period (q : ℕ) := uniformPolynomialBCHPeriod (σ := Unit) D.basis s s D.grid q

lemma periodic {g : Poly D} (hq : 0 < q)
    (hg : D.filtration.PolynomialRationalGrid D.basis wt q g)
    (x y : ℕ) (hxy : x % period D q = y % period D q) :
    (QuotientGroup.mk (valAt D x g) : D.Space) = QuotientGroup.mk (valAt D y g) := by
  classical
  choose P hdeg hden hcast using coord_rational hq hg
  have he (n : ℕ) : realPolynomialBCHMap
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ) P (fun _ => (((n:ℤ):ℝ))) = valAt D n g := by
    apply NilpotentLieBCHGroup.ext
    apply (D.basis.baseChange ℝ).equivFun.injective
    rw [realPolynomialBCHMap_coordinates]
    funext k
    rw [Int.cast_natCast]
    change MvPolynomial.aeval (fun _ => (n:ℝ)) (P k) =
      (D.basis.baseChange ℝ).repr (valAt D n g).coord k
    rw [coord_value,← hcast k,MvPolynomial.eval_map]
    rfl
  rw [← he x,← he y]
  exact (realPolynomialBCHMap_uniform_cosets D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice s D.grid q P hdeg hden D.inner_grid (fun _ => (x:ℤ)) (fun _ => (y:ℤ))
      (fun _ => Nat.modEq_iff_dvd.mp (show y ≡ x [MOD period D q] from hxy.symm))).1

theorem exists_period (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ), 1 ≤ p → D.GeometryComplexityLE p →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Real.exp p →
        ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ Real.exp ((p+C)^C) ∧ ∀ g : Poly D,
          D.filtration.PolynomialRationalGrid D.basis wt q g → ∀ x y : ℕ, x % t = y % t →
          (QuotientGroup.mk (valAt D x g) : D.Space) = QuotientGroup.mk (valAt D y g) := by
  obtain ⟨a,_,hper⟩ := exists_uniformPolynomialBCHPeriod_exp_bound s s
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X+1+Polynomial.C a)^a)
  refine ⟨C,hC,?_⟩
  intro L _ _ d D p hp hD q hq hqp
  refine ⟨period D q, uniformPolynomialBCHPeriod_pos D.basis s s D.grid q D.grid_pos hq,
    ?_, fun _ hg => periodic D hq hg⟩
  have hp0 := zero_le_one.trans hp
  have hp1 : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have h1 := Real.exp_le_exp.mpr hp1
  refine (hper (σ := Unit) D.basis D.grid ⌈Real.exp p⌉₊ q (p+1) (hp0.trans hp1)
    (by simpa only [Fintype.card_fin] using hD.1.trans hp1)
    (by simpa only [Fintype.card_unit,Nat.cast_one] using hp.trans hp1)
    (ceil_exp_le_exp_add_one hp0) (hD.2.1.trans h1) (hqp.trans h1)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))).trans (Real.exp_le_exp.mpr ?_)
  simpa [Polynomial.eval₂_pow] using hbudget p hp0

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Slow
/-! # Metric estimates for the left polynomial factor -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace ArrayChowla.Freeze

private def cost (s : ℕ) (p : ℝ) : ℝ :=
  p + 1 + (p+s*p) + (terms s:ℝ) + s

private lemma cost_bounds (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p+1 ≤ cost s p ∧
    (terms s:ℝ)*Real.exp (p+s*p) ≤ Real.exp (cost s p) ∧
    (terms s:ℝ)*Real.exp (p+s*p)*s ≤ Real.exp (cost s p) := by
  have ht : (terms s:ℝ) ≤ Real.exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hs : (s:ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hu := mul_le_mul_of_nonneg_right ht (Real.exp_pos (p+s*p)).le
  have hsp : 0 ≤ (s:ℝ)*p := by positivity
  unfold cost
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (terms s),Nat.cast_nonneg (α := ℝ) s],
    hu.trans ?_,(mul_le_mul hu hs (Nat.cast_nonneg s) (by positivity)).trans ?_⟩
  · rw [← Real.exp_add, Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  · rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith

theorem exists_slow (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d)
      (p H N : ℝ), 0 ≤ p → D.GeometryComplexityLE p → 0 < H → 0 < N →
      N ≤ Real.exp p * H → ∀ E : Poly D,
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      (∀ x : ℕ, (x:ℝ) ≤ N → Bounded D (valAt D x E) (Real.exp ((p+C)^C))) ∧
      ∀ x y : ℕ, (x:ℝ) ≤ N → (y:ℝ) ≤ N → ∀ δ : ℝ, 0 ≤ δ → |(x:ℝ)-y| ≤ N*δ →
        let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ)
        dist (valAt D x E) (valAt D y E) ≤ Real.exp ((p+C)^C)*δ := by
  obtain ⟨a,_,hbch⟩ := exists_bchBoxMetricConstant_exp_bound s 1
  let X : Polynomial ℕ := Polynomial.X
  let U := X + 1 + (X + Polynomial.C s * X) + Polynomial.C (terms s) + Polynomial.C s
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C a)^a)
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D p H N hp hD hH hN hNH E hE
  let u := cost s p
  obtain ⟨hu,hsize,hdiff⟩ := cost_bounds s hp
  have hpu : p ≤ u := (le_add_of_nonneg_right zero_le_one).trans hu
  have hup := hp.trans hpu
  have htotal : u + (u+a)^a ≤ (p+C)^C := by
    simpa [U,X,u,cost,Polynomial.eval₂_pow] using hbudget p hp
  let B : ℝ≥0 := ⟨Real.exp u,(Real.exp_pos _).le⟩
  have hB : 1 ≤ B := Real.one_le_exp hup
  have hx (x : ℕ) (h : (x:ℝ) ≤ N) : Bounded D (valAt D x E) B :=
    fun k => (slow_size hp hH hN hNH hE h k).trans hsize
  have hb := hbch d ⌈Real.exp p⌉₊ B u hup (hD.1.trans hpu)
    ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hu))
    (by rw [pow_one]; exact Real.exp_le_exp.mpr (by linarith : u ≤ u+2))
  constructor
  · intro x h k
    exact (hx x h k).trans (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (u+a)^a)).trans htotal))
  intro x y hxn hyn δ hδ hxy
  have h := dist_le_bchBoxMetricConstant (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) B hB
    (mul_nonneg (Real.exp_pos u).le hδ) (valAt D x E) (valAt D y E) (hx _ hxn) (hx _ hyn)
    (fun i => (slow_difference hp hH hN hNH hE hxn hyn hδ hxy i).trans
      (mul_le_mul_of_nonneg_right hdiff hδ))
  rw [Fintype.card_fin,← mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos u).le).trans ?_
  rw [← Real.exp_add,add_comm _ u]
  exact Real.exp_le_exp.mpr htotal

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Native
/-! # Quantitative freezing on one long arithmetic progression

The weighted form only needs an equality of observable values on the
input interval, so the factorization may hold modulo a lattice factor.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Finset
open scoped TensorProduct BigOperators

namespace ArrayChowla.Freeze

theorem exists_weighted (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt)
      (E b R : Poly D) (H : ℝ) (ℓ : ℕ) (p : ℝ) (m : ℕ) (w : ℕ → ℂ),
      1 ≤ p → Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ ℓ → (ℓ:ℝ) ≤ Real.exp p*H →
      T.ComplexityLE p → (∀ i < ℓ, ‖w i‖ ≤ 1) →
      (∀ i < ℓ, T.eval (fun _ => i) = sample D T.observable b (valAt D i E) (valAt D i R) i) →
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      D.filtration.PolynomialRationalGrid D.basis wt m R → 0 < m → (m:ℝ) ≤ Real.exp p →
      Real.exp (-p) ≤ ‖𝔼 j ∈ range ℓ, w j * T.eval (fun _ => j)‖ →
      Weighted D T.observable b H ℓ (Real.exp ((p+C)^C)) w := by
  obtain ⟨a,_,hslow⟩ := exists_slow s
  obtain ⟨b',_,hperiod⟩ := exists_period s
  obtain ⟨c,_,hreps⟩ := exists_intrinsic_rational_representatives s
  obtain ⟨C,hC,hlim⟩ := limits a b' c
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T E b R H ℓ p m w hp hH hlo hhi hT hw hf hE hR hm hmp hsig
  have hp0 := zero_le_one.trans hp
  have hh := (Real.exp_pos _).trans_le hH
  have hℓ := (mul_pos (Real.exp_pos _) hh).trans_le hlo
  obtain ⟨B,hB,hpB,hprod,ha,hb,hc,hV⟩ := hlim p hp0
  have hBV : B ≤ Real.exp ((p+C)^C) := by linarith only [hB,big hB hV]
  obtain ⟨hsize,hdist⟩ := hslow D p H ℓ hp0 hT.1 hh hℓ hhi E hE
  obtain ⟨t,ht,htb,htp⟩ := hperiod D p hp hT.1 m hm hmp
  obtain ⟨q,hq,hqb,hrep⟩ := hreps D p hp0 hT.1 m hm hmp
  rw [Real.exp_neg] at hlo hsig
  have hlow : H ≤ ℓ*B := by
    have h := (inv_mul_le_iff₀ (Real.exp_pos p)).mp hlo
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpB (Nat.cast_nonneg ℓ))
  have hsignal := (inv_anti₀ (Real.exp_pos _) hpB).trans hsig
  refine weighted_of_bounds T E b R w hw hf hB hV hH hlow hsignal ht (htb.trans hb)
    (fun x hx i => (hsize x (Nat.cast_le.mpr hx.le) i).trans (ha.trans hBV)) ?_ ?_
  · intro x hx y hy δ hδ hxy
    have hlip : (T.lipBound:ℝ) ≤ Real.exp p := by
      linarith only [Niltest.observable_budget hT,T.normBound.coe_nonneg]
    have hh' := hdist x y (Nat.cast_le.mpr hx.le) (Nat.cast_le.mpr hy.le) δ hδ hxy
    refine (mul_le_mul_of_nonneg_left hh' T.lipBound.coe_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hlip (Real.exp_pos _).le).trans hprod) hδ
  intro x _
  obtain ⟨r,hbr,hgr,γ,hγ,he⟩ := (hrep _ (grid_value hR x)).1
  refine ⟨r,fun i => (hbr i).trans (hc.trans hBV),⟨q,hq,hqb.trans (hc.trans hBV),hgr⟩,?_⟩
  intro j
  refine (htp R hR (x+t*j) x (Nat.add_mul_mod_self_left _ _ _)).trans ?_
  rw [he]
  exact QuotientGroup.mk_mul_of_mem _ hγ

theorem exists_freezing (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt)
      (E b R : Poly D) (H : ℝ) (ℓ : ℕ) (p : ℝ) (m : ℕ),
      1 ≤ p → Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ ℓ → (ℓ:ℝ) ≤ Real.exp p*H →
      T.ComplexityLE p → E*b*R = D.filtration.realification.polynomialOrbitCoordinates wt T.orbit →
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      D.filtration.PolynomialRationalGrid D.basis wt m R → 0 < m → (m:ℝ) ≤ Real.exp p →
      Real.exp (-p) ≤ ‖𝔼 j ∈ range ℓ, T.eval (fun _ => j)‖ →
      Conclusion T b H ℓ (Real.exp ((p+C)^C)) := by
  obtain ⟨C,hC,h⟩ := exists_weighted s
  refine ⟨C,hC,?_⟩
  intro L _ _ _ _ _ _ d D T E b R H ℓ p m hp hH hlo hhi hT he hE hR hm hmp hsig
  apply unweighted
  refine h D T E b R H ℓ p m _ hp hH hlo hhi hT (by simp) ?_ hE hR hm hmp
    (by simpa only [one_mul] using hsig)
  intro i _
  rw [sample,← map_mul,← map_mul,he]
  rfl

end ArrayChowla.Freeze
end
end

-- Chowla.StepDrop.Prepare
/-! # Absorbing the terminal lattice constant and freezing the two outer factors -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L (s+1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

abbrev Refilter.middle (B : Refilter D T H p) : PolyGroup D.filtration.realification :=
  push B.E.filtration D.filtration B.φ B.filtered B.Y

abbrev Refilter.last (B : Refilter D T H p) : PolyGroup D.filtration.realification :=
  B.Z * D.filtration.realification.adaptedConstantGroupHom wt B.κ

theorem Refilter.identity (B : Refilter D T H p) :
    B.X * B.middle * B.last = traj D T := by
  unfold Refilter.last
  rw [← mul_assoc]
  exact B.exactness

theorem Refilter.absorb (B : Refilter D T H p) {c : ℕ} (hc : ProductLaw.{u} (s+1) c)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (hp : 0 ≤ p) (hH : 0 < H) (hD : D.GeometryComplexityLE p) :
    Outer D H ((p+c)^c) B.X B.last := by
  have hl := outer_lattice D hD hH B.κ B.lattice
  have hx : Outer D H p B.X (D.filtration.realification.adaptedConstantGroupHom wt B.κ) :=
    ⟨B.outer.1,hl.2⟩
  have hz : Outer D H p 1 B.Z := ⟨hl.1,B.outer.2⟩
  simpa only [mul_one] using hc D w hw hp hH hD hx hz

structure Prepared (B : Refilter D T H p) (r : ℝ) where
  a : D.RealGroup
  b : D.RealGroup
  left : ArrayChowla.Freeze.Bounded D a (Real.exp r)
  right : ArrayChowla.Freeze.Rational D b (Real.exp r)
  outer : Outer D H r B.X B.last
  hits : Hit (ArrayChowla.Freeze.sample D T.observable B.middle a b) H r

theorem prepare (s : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
      (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
      ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ) (B : Refilter D T H p),
      1 ≤ p → T.ComplexityLE p → Real.exp ((p+A)^A) ≤ H →
      Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H →
      Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
      Nonempty (Prepared B ((p+A)^A)) := by
  obtain ⟨c,hc,hmul⟩ := product_law.{u} (s+1)
  obtain ⟨b,hb,hfreeze⟩ := ArrayChowla.Freeze.exists_freezing.{u} (s+1)
  obtain ⟨A,hA,hcost⟩ := compose c b
  refine ⟨A,hA,?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H B hp hT hH hn hn' hB
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  let r := (p+c)^c
  have hpr : p ≤ r := growth hc hp'
  have hr := hp'.trans hpr
  have hcost' := hcost p hp'
  have hrb := growth hb hr
  have hpr' := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have ho := B.absorb hmul w hw hp' hH' hT.1
  obtain ⟨m,hm,hm',hz⟩ := ho.2
  have hhi := hn'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  have hlow := (mul_le_mul_of_nonneg_right hpr' hH'.le).trans hn
  have hF := hfreeze D T B.X B.middle B.last H n r m (hp.trans hpr)
    ((Real.exp_le_exp.mpr hcost').trans hH) hlow hhi (hT.mono hpr) B.identity ho.1 hz hm hm'
    (hpr'.trans hB)
  obtain ⟨a,z,ha,⟨q,hq,hq',hz'⟩,hh⟩ := freeze_hit D T B.middle
    (hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrb) hH'.le)) hF
  have hex := Real.exp_le_exp.mpr hcost'
  exact ⟨⟨a,z,fun i => (ha i).trans hex,⟨q,hq,hq'.trans hex,hz'⟩,
    ho.mono D hH' (hrb.trans hcost'),hh.mono hH' hcost'⟩⟩

end ArrayChowla.StepDrop
end
end

-- Chowla.OrbitReduction.Net
/-! # The coefficient reduction input for polynomial wave nets -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
namespace ArrayChowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

theorem reduction (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    OrbitNet.Reduction F.realification (Γ.map NilpotentLieBCHGroup.realificationHom)
      (e.baseChange ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_bounded_representative F e Γ hl hin
  refine ⟨C,hC,?_⟩
  intro g
  obtain ⟨g',hg',hb⟩ := h (fun _ : Unit => 1) g
  exact ⟨g',fun t => hg' (fun _ => t),hb⟩

end ArrayChowla.OrbitReduction
end
end

-- Chowla.OrbitNet.Reduced
/-! # Entropy for a fixed rational polynomial-orbit family

A single inner lattice grid is enough to bound the coefficients.
The dimensions, basis, and observable remain fixed. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L) (Λ : Subgroup G.Group)

/-- A logarithmic bound in the word length and reciprocal accuracy, for
the right-translation estimate on a fixed quotient. -/
theorem grid_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (F : G.realification.Group ⧸ (Λ.map NilpotentLieBCHGroup.realificationHom) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) x t) - F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) y t)‖ ≤ η :=
  coordinate_labels G (Λ.map NilpotentLieBCHGroup.realificationHom) e F (OrbitReduction.reduction G e Λ hl hin) hK hF

end ArrayChowla.OrbitNet
end
end
