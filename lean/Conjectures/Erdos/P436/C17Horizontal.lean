import Mathlib
import Conjectures.Erdos.P436.C09Subdirect
import Conjectures.Erdos.P436.C16StepDrop

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Ladder.Theta
/-! # A prime count uniform in shrinking relative widths -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Ladder

/-- The sole prime number theorem input for short multiplicative bands. -/
def Theta : Prop :=
  ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / (Real.log x)^2

theorem pow_lower {ξ : ℝ} (h : 0 ≤ ξ) : 1+ξ/2 ≤ (2:ℝ)^ξ := by
  have hlog : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hlog h,Real.add_one_le_exp (Real.log 2 * ξ)]

/-- Strict containment suffices, so integer endpoints may be excluded.
The test set P may also contain arbitrary additional integers. -/
theorem Theta.count (h : Theta) :
    ∀ᶠ X : ℝ in atTop, ∀ (ξ : ℝ) (P : Finset ℕ),
      100 / (Real.log X)^2 ≤ ξ → ξ ≤ 1 →
      (∀ p : ℕ, Nat.Prime p → X < p → (p:ℝ) < X * (2:ℝ)^ξ → p ∈ P) →
      X * ξ ≤ 32 * (P.card:ℝ) * Real.log X := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℝ)] with X hx hx'
  intro ξ P hl hu hm
  have hX : 0 < X := by linarith
  have hlog := Real.log_pos (by linarith : 1 < X)
  have hξ : 0 < ξ := (by positivity : 0 < 100/(Real.log X)^2).trans_le hl
  let Y := X + X*ξ/4
  have hxy : X ≤ Y := by unfold Y; linarith [mul_pos hX hξ]
  have hy : Y ≤ 2*X := by unfold Y; nlinarith
  have ht : Y < X * (2:ℝ)^ξ := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pow_lower hξ.le) hX.le)
    unfold Y
    nlinarith
  have hlo : X*ξ/8 ≤ Chebyshev.theta Y - Chebyshev.theta X := by
    have h₁ := (abs_le.mp (hN X hx)).2
    have h₂ := (abs_le.mp (hN Y (hx.trans hxy))).1
    have he : X/(Real.log X)^2 ≤ X*ξ/100 := by
      have hv := mul_le_mul_of_nonneg_left hl hX.le
      rw [← mul_div_assoc] at hv
      rw [← mul_one_div]
      linarith [show X * (1 / Real.log X ^ 2) = (X * 100 / Real.log X ^ 2) / 100 by ring]
    have hf : Y/(Real.log Y)^2 ≤ 2 * (X*ξ/100) := by
      calc
        _ ≤ 2*X/(Real.log X)^2 := div_le_div₀ (by positivity) hy
          (by positivity) (pow_le_pow_left₀ hlog.le (Real.log_le_log hX hxy) _)
        _ ≤ _ := by rw [mul_div_assoc]; linarith
    unfold Y at *
    linarith [mul_pos hX hξ]
  let S := (Ioc 0 ⌊X⌋₊).filter Nat.Prime
  let T := (Ioc 0 ⌊Y⌋₊).filter Nat.Prime
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₃,h₄.trans (Nat.floor_mono hxy)⟩,h₂⟩
  have hmem (p : ℕ) (hp : p ∈ T \ S) : p ∈ P ∧ Real.log p ≤ 2*Real.log X := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_Ioc.mp h₃
    have h₇ : ⌊X⌋₊ < p := lt_of_not_ge (fun hh =>
      h₂ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₅,hh⟩,h₄⟩))
    have h₈ := (Nat.le_floor_iff (hX.le.trans hxy)).mp h₆
    refine ⟨hm p h₄ ((Nat.floor_lt hX.le).mp h₇) (h₈.trans_lt ht),?_⟩
    have h₉ := Real.log_le_log (by positivity : 0 < (p:ℝ))
      (h₈.trans (hy.trans (show 2*X ≤ X^2 by nlinarith)))
    rw [Real.log_pow] at h₉
    simpa using h₉
  have hc : (T\S).card ≤ P.card := card_le_card (fun p hp => (hmem p hp).1)
  have hhi : Chebyshev.theta Y - Chebyshev.theta X ≤ (P.card:ℝ) * (2*Real.log X) := by
    change (∑ p ∈ T, Real.log p) - (∑ p ∈ S, Real.log p) ≤ _
    rw [← sum_sdiff_eq_sub hsub]
    calc
      _ ≤ ∑ _ ∈ T\S, 2*Real.log X := sum_le_sum fun p hp => (hmem p hp).2
      _ = ((T\S).card:ℝ) * (2*Real.log X) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
  linarith [mul_pos hX hξ]

end Chowla.Ladder
end
end

-- Chowla.Ladder.ThetaGRH
/-! # Supplying the prime number theorem input from the zeta estimate -/

noncomputable section
noncomputable section
open Filter ErdosGRH

namespace Chowla.Ladder

theorem theta_of_zeta (hζ : ZetaNonvanishingRightOfHalf) : Theta := by
  obtain ⟨C,hC⟩ := chebyshev_psi_of_zeta hζ
  have ho := isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ) < 1/2)
  have hp : 0 < 2 + |C| := by positivity
  have hs := ho.def (show 0 < (2 + |C|)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,hs]
    with x hx hl h
  have hx' : 0 < x := by linarith
  have hl' : 0 < Real.log x := by linarith
  change ‖Real.log x ^ (6:ℝ)‖ ≤ _ * ‖x ^ ((1:ℝ) / 2)‖ at h
  rw [← Real.sqrt_eq_rpow, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have h₁ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
  have h₂ : Real.log x ≤ Real.log x ^ 4 := le_self_pow₀ hl (by decide)
  have h₃ : |Chebyshev.theta x - x| ≤ (2+|C|)*Real.sqrt x*Real.log x^4 := by
    calc
      _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
      _ ≤ 2*Real.sqrt x*Real.log x^4 + |C| * Real.sqrt x*Real.log x^4 := by
        rw [abs_sub_comm (Chebyshev.theta x)]
        exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
          ((hC x (by linarith)).trans (by gcongr; exact le_abs_self _))
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2+|C|)*Real.sqrt x*Real.log x^4 * Real.log x^2 :=
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
    _ = (2+|C|)*Real.sqrt x*Real.log x^6 := by ring
    _ ≤ (2+|C|)*Real.sqrt x*((2+|C|)⁻¹ * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = x := by
      field_simp
      exact Real.sq_sqrt hx'.le

theorem theta_of_grh (h : DirichletLNonvanishingRightOfHalf) : Theta :=
  theta_of_zeta (zetaNonvanishing_of_GRH h)

end Chowla.Ladder
end
end

-- Chowla.Adapted.Basis
/-! # A controlled change of basis for a fixed nilmanifold

The adapted basis uses the same index type as the original basis. The
rational and real Lie groups, lattices and filtrations remain unchanged.
-/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}

/-- The index `n` allows the basis to be constructed first in the intrinsic
dimension and then taken in the original index type without transporting
the original model. -/
structure Control (D : RationalFilteredNilmanifold L s d) (p : ℝ) (n : ℕ) where
  basis : Basis (Fin n) ℚ L
  weight : Fin n → ℕ
  sorted : Monotone weight
  central : IsCentralLieBasis basis
  layers : ∀ j, D.filtration.layer j = Submodule.span ℚ (basis '' {i | j ≤ weight i})
  grid : ℕ
  grid_pos : 0 < grid
  inner : scaledIntegerGrid grid ⊆ bchSubgroupCoordinates basis D.lattice
  outer : bchSubgroupCoordinates basis D.lattice ⊆ denominatorGrid grid
  grid_le : (grid:ℝ) ≤ exp ((p+3)^9)
  forward : ∀ i j, RationalHeightLE (D.basis.repr (basis i) j) ⌈exp p⌉₊
  backward : ∀ i j, RationalHeightLE (basis.repr (D.basis i) j)
    (rationalSolveHeight n ⌈exp p⌉₊)
  bracket : ∀ i j k, rationalLogHeight (lieStructureConstants basis i j k) ≤ (p+3)^11
  nonneg : 0 ≤ p
  original : D.GeometryComplexityLE p

theorem exists_control (D : RationalFilteredNilmanifold L s d)
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    Nonempty (Control D p d) := by
  have hr : finrank ℚ L = d := by rw [finrank_eq_card_basis D.basis, Fintype.card_fin]
  suffices Nonempty (Control D p (finrank ℚ L)) by rwa [hr] at this
  have hd : (Fintype.card (Fin d):ℝ) ≤ p+1 := by
    rw [Fintype.card_fin]; linarith [hD.1]
  obtain ⟨b,w,N,hw,hc,hl,hb,hi,hs,hN,hN',hin,hout⟩ :=
    D.filtration.exists_adapted_basis_and_grid D.basis (fun i => D.layerBasis i)
      (fun i => (D.layerBasis i).span_eq) D.lattice (one_le_ceil_exp p) D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.2 i j k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid (by linarith : 0 ≤ p+1) hd (ceil_exp_le_exp_add_one hp)
      (hD.2.1.trans (exp_le_exp.mpr (by linarith)))
  have he : p+1+2 = p+3 := by ring
  rw [he] at hN' hs
  exact ⟨⟨b,w,hw,hc,hl,N,hN,hin,hout,hN',hb,hi,
    fun i j k => (rationalLogHeight_le_iff _ _).mpr (hs i j k),hp,hD⟩⟩

namespace Control

variable {D : RationalFilteredNilmanifold L s d} (A : Control D p d)

def model : RationalFilteredNilmanifold L s d :=
  D.filtration.ofAdaptedBasis A.basis A.weight A.layers D.lattice A.grid A.grid_pos A.inner A.outer

theorem model_layers (j : ℕ) :
    A.model.filtration.layer j = Submodule.span ℚ (A.model.basis '' {i | j ≤ A.weight i}) :=
  A.layers j

theorem geometry : A.model.GeometryComplexityLE ((p+3)^11) := by
  have hp := A.nonneg
  have hb : 1 ≤ p+3 := by linarith
  have h₁ : p+3 ≤ (p+3)^11 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ 11 by decide)
  exact D.filtration.ofAdaptedBasis_geometry A.basis A.weight A.layers D.lattice
    A.grid A.grid_pos A.inner A.outer (by positivity) (by linarith [A.original.1])
    (A.grid_le.trans (exp_le_exp.mpr (pow_le_pow_right₀ hb (by decide)))) A.bracket

theorem forward_height (i j : Fin d) :
    rationalLogHeight (D.basis.repr (A.model.basis i) j) ≤ p+1 :=
  rationalLogHeight_le_of_height (A.forward i j) (ceil_exp_le_exp_add_one A.nonneg)

theorem inverse_bound (A : Control D p d) :
    (rationalSolveHeight d ⌈exp p⌉₊:ℝ) ≤ exp ((p+3)^5) := by
  rw [show p+3 = p+1+2 by ring]
  exact rationalSolveHeight_le_budget d ⌈exp p⌉₊ (by linarith [A.nonneg])
    (by linarith [A.original.1]) (ceil_exp_le_exp_add_one A.nonneg)

theorem backward_height (i j : Fin d) :
    rationalLogHeight (A.model.basis.repr (D.basis i) j) ≤ (p+3)^5 :=
  rationalLogHeight_le_of_height (A.backward i j) A.inverse_bound

end Control
end Chowla.Adapted
end

-- Chowla.Adapted.Metric
/-! # Two-sided metric comparison on the same quotient -/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem comparison_cost (hp : 0 ≤ p) : ((p+3)^5 + 2)^2 ≤ (p+3)^11 := by
  have h : 1 ≤ p+3 := by linarith
  have h₁ : p+3 ≤ (p+3)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ 5 by decide)
  calc
    _ ≤ 3 * ((p+3)^5)^2 := by nlinarith [show 3 ≤ (p+3)^5 by linarith]
    _ ≤ (p+3) * ((p+3)^5)^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

namespace Control

variable (A : Control D p d)

/-- A coordinate change controls both quotient distances. The arguments
are the very same cosets in both metrics. -/
theorem compare_dist (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist A.model.Space A.model.metricSpace.toDist x y ∧
    @dist A.model.Space A.model.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist D.Space D.metricSpace.toDist x y := by
  have hp := A.nonneg
  let B : ℝ≥0 := ⟨exp ((p+3)^5), (exp_pos _).le⟩
  have hb : p+1 ≤ (p+3)^5 := by
    have h : p+3 ≤ (p+3)^5 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith : 1 ≤ p+3) (show 1 ≤ 5 by decide)
    linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ (p+3)^5 := by
    rw [Fintype.card_fin]
    linarith [A.original.1]
  have h₁ (i j : Fin d) :
      |(D.basis.baseChange ℝ).repr ((A.basis.baseChange ℝ) j) i| ≤ B := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_one]
    exact (A.forward j i).abs_real_le.trans
      ((ceil_exp_le_exp_add_one hp).trans (exp_le_exp.mpr hb))
  have h₂ (j i : Fin d) :
      |(A.basis.baseChange ℝ).repr ((D.basis.baseChange ℝ) i) j| ≤ B := by
    rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul]
    simp only [Rat.smul_def, mul_one]
    exact (A.backward i j).abs_real_le.trans A.inverse_bound
  have h := NilpotentLieBCHGroup.basisQuotientDist_exp_compare
    (A.basis.baseChange ℝ) (D.basis.baseChange ℝ) D.realLattice
    D.realLattice_closed_discrete.1 B (by positivity : 0 ≤ (p+3)^5)
    hd hd le_rfl h₁ h₂ x y
  have he := exp_le_exp.mpr (comparison_cost hp)
  constructor
  · let _ := A.model.metricSpace
    exact h.1.trans (mul_le_mul_of_nonneg_right he (@dist_nonneg A.model.Space _ x y))
  let _ := D.metricSpace
  exact h.2.trans (mul_le_mul_of_nonneg_right he (@dist_nonneg D.Space _ x y))

theorem original_dist_le (x y : D.Space) :
    @dist D.Space D.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist A.model.Space A.model.metricSpace.toDist x y :=
  (A.compare_dist x y).1

theorem adapted_dist_le (x y : D.Space) :
    @dist A.model.Space A.model.metricSpace.toDist x y ≤
      exp ((p+3)^11) * @dist D.Space D.metricSpace.toDist x y :=
  (A.compare_dist x y).2

end Control
end Chowla.Adapted
end

-- Chowla.Adapted.Niltest
/-! # Transport of niltests and their pointwise identities -/

noncomputable section

open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

theorem enlarged_budget {p : ℝ} (hp : 0 ≤ p) :
    p + (p+3)^11 ≤ (p+12)^12 := by
  have h1 : 1 ≤ p+3 := by linarith
  have h2 : p+3 ≤ (p+3)^11 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 11 by decide)
  calc
    _ ≤ (p+3)^11 * 2 := by linarith
    _ ≤ (p+12)^11 * (p+12) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
        (by norm_num) (by positivity)
    _ = _ := by rw [← pow_succ]

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

namespace Control

variable (A : Control D p d) {w : σ → ℕ}

def factor (p : ℝ) : ℝ≥0 := ⟨exp ((p+3)^11), (exp_pos _).le⟩

/-- The orbit and the function on cosets are definitionally identical.
Only the metric changes. -/
def rebase (T : D.Niltest w) : A.model.Niltest w where
  orbit := T.orbit
  observable := T.observable
  normBound := T.normBound
  lipBound := T.lipBound * factor p
  norm_le := T.norm_le
  lipschitz := by
    let := A.model.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have ht : dist (T.observable x) (T.observable y) ≤
        (T.lipBound:ℝ) * @dist D.Space D.metricSpace.toDist x y := by
      let := D.metricSpace
      exact T.lipschitz.dist_le_mul x y
    rw [NNReal.coe_mul, mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (A.original_dist_le x y) T.lipBound.coe_nonneg)

theorem rebase_eval (T : D.Niltest w) (z : σ → ℤ) :
    (A.rebase T).eval z = T.eval z := rfl

theorem rebase_norm (T : D.Niltest w) :
    (A.rebase T).normBound = T.normBound := rfl

theorem rebase_complexity {T : D.Niltest w} (h : T.ComplexityLE p) :
    (A.rebase T).ComplexityLE ((p+12)^12) := by
  have hp := A.nonneg
  have he := enlarged_budget hp
  have hh : 1 ≤ exp ((p+3)^11) := Real.one_le_exp (by positivity)
  refine ⟨A.geometry.mono _ ((le_add_of_nonneg_left hp).trans he), ?_⟩
  change Real.log (2+(T.normBound:ℝ)+(T.lipBound:ℝ)*exp ((p+3)^11)) ≤ _
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    _ ≤ (2+(T.normBound:ℝ)+(T.lipBound:ℝ)) * exp ((p+3)^11) := by
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (by positivity) hh) _
    _ ≤ exp p * exp ((p+3)^11) :=
      mul_le_mul_of_nonneg_right (RationalFilteredNilmanifold.Niltest.observable_budget h)
        (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr he

end Control
end Chowla.Adapted
end

-- Chowla.StepDrop.Top
/-! # A top quotient with a controlled adapted basis -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module

namespace Chowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)

theorem top_model {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (f : ℕ) (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s+1)) s f),
      Q.filtration = D.filtration.quotientTop ∧
      Q.lattice = D.lattice.map
        (D.filtration.quotientStepHom (D.filtration.layerIdeal (s+1)) le_rfl) ∧
      Q.GeometryComplexityLE ((p+3)^11) ∧
      MatrixBound D Q (topProjection D.filtration).toLinearMap ((p+3)^11) ∧
      ∃ w : Fin f → ℕ, ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i}) := by
  classical
  obtain ⟨A⟩ := Chowla.Adapted.exists_control D hp hD
  let I := D.filtration.layerIdeal (s+1)
  let S := {i | s+1 ≤ A.weight i}
  have hspan : I.toSubmodule = Submodule.span ℚ (A.basis '' S) := A.layers (s+1)
  let Q := D.filtration.coordinateQuotientModel A.basis A.weight A.layers I
    (t := s) le_rfl S hspan D.lattice A.grid A.grid_pos A.inner A.outer
  refine ⟨_,Q,rfl,rfl,?_,?_,quotientFinWeight A.weight S,?_⟩
  · exact D.filtration.coordinateQuotientModel_geometry A.basis A.weight A.layers I
      (t := s) le_rfl S hspan D.lattice A.grid A.grid_pos A.inner A.outer
      (by positivity) (by simpa only [Fintype.card_fin] using A.geometry.1)
      A.geometry.2.1 A.bracket
  · intro i j
    change rationalLogHeight ((quotientFinBasis A.basis I S hspan).repr
      (I.toSubmodule.mkQ (D.basis i)) j) ≤ _
    rw [quotientFinBasis, Basis.repr_reindex_apply,
      supportedQuotientBasis_repr_mk A.basis I.toSubmodule S hspan]
    exact (A.backward_height i _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  · exact D.filtration.quotientFinBasis_layers A.basis A.weight A.layers I le_rfl S hspan

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.PullBound
/-! # Grid denominators and slow factors on a progression -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Progression
/-! # Transport the subgroup criterion from intervals to progressions -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Zero
/-! # Degree zero in the central-direction criterion -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

theorem zero : Criterion.{u} 0 2 := by
  intro L _ _ d _ _ _ _ D _ _ T a q n p H _ _ hH _ _ _ _ _ hB
  have h0 (x : ℝ ⊗[ℚ] L) : x = 0 := by
    have hx : x ∈ D.filtration.realification.layer (0+1) := by
      rw [D.filtration.realification.one_eq_top]
      exact Submodule.mem_top
    rwa [D.filtration.realification.terminal, Submodule.mem_bot] at hx
  have hH' := (Real.exp_pos _).trans_le hH
  have hnonzero : ∃ x, T.observable x ≠ 0 := by
    by_contra! h
    unfold Bias at hB
    simp only [RationalFilteredNilmanifold.Niltest.eval, h, Finset.expect, Finset.sum_const_zero,
      smul_zero, norm_zero] at hB
    exact (Real.exp_pos _).not_ge hB
  refine ⟨⊥, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · apply le_antisymm _ bot_le
      rw [Submodule.span_le]
      rintro _ ⟨_,rfl⟩
      exact Submodule.zero_mem _
    · intro i j
      simp [rationalLogHeight]
      positivity
  · intro z _ _ u hu
    have hz : z = 1 := NilpotentLieBCHGroup.ext (h0 z.coord)
    obtain ⟨x,hx⟩ := hnonzero
    have h := hu x
    rw [hz, one_smul] at h
    exact mul_right_cancel₀ hx (h.symm.trans (one_mul _).symm)
  · refine ⟨1,traj D T,1,1, by simp, ?_, by decide, ?_, ?_, ?_⟩
    · intro α i
      rw [h0 (coefficients _ α), map_zero, Finsupp.zero_apply, abs_zero]
      exact div_nonneg (Real.exp_pos _).le (monomialScale_pos _ (fun _ => hH') _).le
    · rw [Nat.cast_one]
      exact Real.one_le_exp (sq_nonneg _)
    · refine ⟨fun _ => 0, ?_⟩
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_zero]
      rw [h0 (coefficients _ z.1), map_zero, Finsupp.zero_apply, mul_zero]
    · intro α
      rw [h0 (coefficients _ α)]
      exact LieSubalgebra.zero_mem _

end Chowla.StepDrop
end
end

-- Chowla.Horizontal.Variation
/-! # Freezing scalar polynomials on short integer intervals

The interpolation uses only integer sample values. Thus a horizontal
approximation on a block suffices, even without an ambient real window.
-/

noncomputable section

open Finset Polynomial
namespace Chowla.Horizontal
open PrimeTwist.Spectrum

variable {A h u : ℕ} {V Z : ℝ}

def slope (A : ℕ) (Z : ℝ) : ℝ :=
  ∑ i ∈ range (A+1), rowWeight A i * i * Z^(i-1)

theorem slope_nonneg (A : ℕ) (hZ : 0 ≤ Z) : 0 ≤ slope A Z :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (rowWeight_nonneg A i)
    (Nat.cast_nonneg _)) (pow_nonneg hZ _)

theorem eval_diff {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ i ∈ range (A+1), |P.eval (i:ℝ)| ≤ V)
    {x y : ℝ} (hx : |x| ≤ Z) (hy : |y| ≤ Z) :
    |P.eval x - P.eval y| ≤ slope A Z * V * |x-y| := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP),eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← sum_sub_distrib,slope,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,abs_mul]
  calc
    _ ≤ rowWeight A i * V * (|x-y| * i * Z^(i-1)) := by
      apply mul_le_mul (interpolate_coeff hP hv i) _ (abs_nonneg _)
        (mul_nonneg (rowWeight_nonneg _ _) hV)
      exact (abs_pow_sub_pow_le x y i).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _) (by positivity))
    _ = _ := by ring

def freezeCost (A : ℕ) : ℝ :=
  (1 + slope A (2 * (A+1))) * (2 * (A+1))

theorem freezeCost_ge (A : ℕ) : 2 * ((A:ℝ)+1) ≤ freezeCost A := by
  apply le_mul_of_one_le_left (by positivity : 0 ≤ 2 * ((A:ℝ)+1))
  exact le_add_of_nonneg_right (slope_nonneg _ (by positivity))

theorem freezeCost_pos (A : ℕ) : 0 < freezeCost A :=
  (by positivity : 0 < 2 * ((A:ℝ)+1)).trans_le (freezeCost_ge _)

theorem osc_long {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hh : A+1 ≤ h) (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h)) :
    |P.eval (n:ℝ) - P.eval (m:ℝ)| * h ≤ freezeCost A * V * |(n:ℝ) - m| := by
  let a := h/(A+1)
  have ha : 0 < a := Nat.div_pos hh (Nat.succ_pos _)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have ha1 : a*(A+1) ≤ h := Nat.div_mul_le_self _ _
  have ha2 : h ≤ a*(2*(A+1)) := calc
    _ ≤ (a+1)*(A+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self a) |>.le
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  let Q := P.comp (C (u:ℝ) + C (a:ℝ) * X)
  have hQ : Q.natDegree ≤ A := by
    have hd : (C (u:ℝ) + C (a:ℝ)*X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hP hd).trans (by simp))
  have hq : ∀ i ∈ range (A+1), |Q.eval (i:ℝ)| ≤ V := by
    intro i hi
    have hin : u+a*i ∈ Ico u (u+h) :=
      mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left
        ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) ha).trans_le ha1) u⟩
    simpa [Q,eval_comp] using hv _ hin
  let Z : ℝ := 2*((A:ℝ)+1)
  have hZ : (h:ℝ) ≤ a*Z := by unfold Z; exact_mod_cast ha2
  let v := fun n : ℕ => ((n:ℝ)-u)/a
  have vb (n : ℕ) (hn : n ∈ Ico u (u+h)) : |v n| ≤ Z := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hn
    have h₁ : (u:ℝ) ≤ n := by exact_mod_cast hl
    have h₂ : (n:ℝ) < (u:ℝ)+h := by exact_mod_cast hr
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) ha'.le),div_le_iff₀ ha']
    linarith
  have ve (n : ℕ) : Q.eval (v n) = P.eval (n:ℝ) := by
    simp only [Q,v,eval_comp,eval_add,eval_mul,eval_C,eval_X]
    congr 1
    field_simp
    ring
  have e := eval_diff hQ hV hq (vb _ hn) (vb _ hm)
  have eq : |v n - v m| = |(n:ℝ) - m|/a := by
    rw [show v n - v m = ((n:ℝ) - m)/a by unfold v; ring,abs_div,abs_of_pos ha']
  rw [ve,ve,eq] at e
  have hs := slope_nonneg A (by unfold Z; positivity : 0 ≤ Z)
  calc
    _ ≤ (slope A Z * V * (|(n:ℝ) - m|/a)) * (a*Z) :=
      mul_le_mul e hZ (by positivity) (by positivity)
    _ = slope A Z * Z * V * |(n:ℝ) - m| := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hV
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (by unfold Z; positivity : 0 ≤ Z)

theorem oscillation {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h)) :
    |P.eval (n:ℝ) - P.eval (m:ℝ)| * h ≤ freezeCost A * V * |(n:ℝ) - m| := by
  by_cases hh : A+1 ≤ h
  · exact osc_long hP hh hV hv hn hm
  by_cases he : n = m
  · simp [he]
  have h1 : 1 ≤ |(n:ℝ) - m| := by
    rcases lt_or_gt_of_ne he with hl | hl
    · have hi : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hi : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hh' : (h:ℝ) ≤ (A:ℝ)+1 := by exact_mod_cast (lt_of_not_ge hh).le
  calc
    _ ≤ (V+V) * h :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hv _ hn) (hv _ hm)))
        (Nat.cast_nonneg _)
    _ = (2*(h:ℝ))*V := by ring
    _ ≤ freezeCost A * V := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)).trans (freezeCost_ge A)) hV
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (freezeCost_pos _).le hV) h1

end Chowla.Horizontal
end

-- Chowla.Horizontal.Bucket
/-! # Cutting a block into uniform time cells -/

noncomputable section

open Finset Polynomial
namespace Chowla.Horizontal

variable {J u h l r i : ℕ}

def bucket (u h J n : ℕ) : ℕ := ((n-u)*J)/h

theorem bucket_mono (u h J : ℕ) : Monotone (bucket u h J) :=
  fun _ _ he => Nat.div_le_div_right (Nat.mul_le_mul_right J (Nat.sub_le_sub_right he u))

theorem bucket_lt {n : ℕ} (hJ : 0 < J) (hn : n ∈ Ico u (u+h)) :
    bucket u h J n < J := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hn
  rw [bucket,Nat.div_lt_iff_lt_mul (by omega : 0 < h),mul_comm J]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hJ

theorem bucket_width {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h))
    (he : bucket u h J n = bucket u h J m) :
    |(n:ℝ)-m| * J ≤ h := by
  obtain ⟨hna,hnb⟩ := mem_Ico.mp hn
  obtain ⟨hma,hmb⟩ := mem_Ico.mp hm
  have hh : 0 < h := by omega
  let i := bucket u h J n
  have aux (a : ℕ) (ha : u ≤ a) (hb : bucket u h J a = i) :
      (i:ℝ)*h ≤ ((a:ℝ)-u)*J ∧ ((a:ℝ)-u)*J < ((i:ℝ)+1)*h := by
    rw [← Nat.cast_sub ha]
    constructor
    · exact_mod_cast (Nat.le_div_iff_mul_le hh).mp hb.ge
    · exact_mod_cast (Nat.div_lt_iff_lt_mul hh).mp (hb.trans_lt (Nat.lt_succ_self _))
  have h₁ := aux n hna rfl
  have h₂ := aux m hma he.symm
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) J),← abs_mul,abs_le]
  constructor <;> linarith

theorem bucket_interval (hL : u ≤ l) (_hR : l ≤ r) (hT : r ≤ u+h) (J i : ℕ) :
    ∃ l' r' : ℕ, u ≤ l' ∧ l' ≤ r' ∧ r' ≤ u+h ∧
      ∀ n, n ∈ Ico l' r' ↔ n ∈ Ico l r ∧ bucket u h J n = i := by
  let I := (Ico l r).filter (fun n => bucket u h J n = i)
  by_cases hi : I.Nonempty
  · let a := I.min' hi
    let b := I.max' hi
    obtain ⟨ha,ha'⟩ := mem_filter.mp (show a ∈ I from min'_mem I hi)
    obtain ⟨hb,hb'⟩ := mem_filter.mp (show b ∈ I from max'_mem I hi)
    have hab : a ≤ b := min'_le I _ (max'_mem I hi)
    rw [mem_Ico] at ha hb
    refine ⟨a,b+1,by omega,by omega,by omega,fun n => ?_⟩
    constructor
    · intro hn
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
      refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,le_antisymm ?_ ?_⟩
      · exact (bucket_mono u h J (Nat.le_of_lt_succ h₂)).trans_eq hb'
      · exact ha'.symm.trans_le (bucket_mono u h J h₁)
    · intro hn
      have hn' : n ∈ I := mem_filter.mpr hn
      exact mem_Ico.mpr ⟨min'_le I n hn',Nat.lt_succ_of_le (le_max' I n hn')⟩
  · refine ⟨u,u,le_rfl,le_rfl,Nat.le_add_right _ _,fun n => ?_⟩
    exact iff_of_false (by simp) (fun hn => hi ⟨n,mem_filter.mpr hn⟩)

theorem freeze {P : ℝ[X]} {A : ℕ} {V δ : ℝ} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    (hδ : 0 < δ) (hcost : freezeCost A * V ≤ δ * J)
    (i : ℕ) :
    ∃ c : ℝ, |c| ≤ V ∧ ∀ n ∈ Ico u (u+h), bucket u h J n = i →
      |P.eval (n:ℝ) - c| ≤ δ := by
  by_cases hi : ∃ m ∈ Ico u (u+h), bucket u h J m = i
  · obtain ⟨m,hm,he⟩ := hi
    refine ⟨_,hv m hm,fun n hn hn' => ?_⟩
    have hw := bucket_width hn hm (hn'.trans he.symm)
    have hh : (0:ℝ) < h := by
      rw [mem_Ico] at hm
      exact_mod_cast (by omega : 0 < h)
    apply le_of_mul_le_mul_right _ hh
    calc
      _ ≤ freezeCost A * V * |(n:ℝ) - m| := oscillation hP hV hv hn hm
      _ ≤ δ * J * |(n:ℝ) - m| :=
        mul_le_mul_of_nonneg_right hcost (abs_nonneg _)
      _ = δ * (|(n:ℝ)-m| * J) := by ring
      _ ≤ δ * h := mul_le_mul_of_nonneg_left hw hδ.le
  · exact ⟨0,by simpa using hV,fun n hn he => False.elim (hi ⟨n,hn,he⟩)⟩

end Chowla.Horizontal
end

-- Chowla.Horizontal.Slow
/-! # Slowing a filtration for a bounded-degree logarithm

Dividing the layer index by a fixed integer (rounded up) preserves the
Lie-bracket condition. The corresponding nilmanifold uses exactly the
same basis and lattice. This lets us lift arbitrary low-degree polynomials
into the resulting model without adapting their individual coefficients.
-/

noncomputable section

open OAI.Erdos3 Module
open scoped TensorProduct
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

def level (t i : ℕ) : ℕ := i.pred / (t+1) + 1

theorem level_le {t i j : ℕ} (hj : 0 < j) : level t i ≤ j ↔ i ≤ j*(t+1) := by
  rw [level,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega)]
  have h := Nat.mul_pos hj (show 0 < t+1 by omega)
  cases i <;> simp only [Nat.pred_zero,Nat.pred_succ] <;> omega

theorem level_add (t i j : ℕ) : level t (i+j) ≤ level t i + level t j := by
  have h (i : ℕ) : 0 < level t i := Nat.succ_pos _
  have e (i : ℕ) := (level_le (t := t) (i := i) (h i)).mp le_rfl
  rw [level_le (Nat.add_pos_left (h i) _),add_mul]
  exact Nat.add_le_add (e i) (e j)

def slow (F : NilpotentLieFiltration L s) (t : ℕ) :
    NilpotentLieFiltration L (s*(t+1)) where
  layer i := F.layer (level t i)
  antitone _ _ h := F.antitone (Nat.succ_le_succ
    (Nat.div_le_div_right (Nat.pred_le_pred h)))
  one_eq_top := by simpa [level] using F.one_eq_top
  lie_mem {i j _ _} ha hb := F.antitone (level_add t i j) (F.lie_mem ha hb)
  terminal := by simpa [level] using F.terminal

theorem slow_top (F : NilpotentLieFiltration L s) {t i : ℕ} (hi : i ≤ t+1) :
    (slow F t).layer i = ⊤ := by
  apply top_unique
  rw [← F.one_eq_top]
  exact F.antitone ((level_le Nat.one_pos).mpr (by simpa))

def slowModel (D : RationalFilteredNilmanifold L s d) (t : ℕ) :
    RationalFilteredNilmanifold L (s*(t+1)) d where
  filtration := slow D.filtration t
  basis := D.basis
  layerBasis i := D.layerBasis ⟨i.val / (t+1), by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega), add_mul, one_mul]
    omega⟩
  lattice := D.lattice.map (NilpotentLieBCHGroup.changeStep D.filtration.lowerCentralSeries_eq_bot
    (slow D.filtration t).lowerCentralSeries_eq_bot).toMonoidHom
  grid := D.grid
  grid_pos := D.grid_pos
  inner_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.inner_grid
  outer_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.outer_grid

theorem slowModel_geometry (D : RationalFilteredNilmanifold L s d) (t : ℕ)
    {p : ℝ} (hD : D.GeometryComplexityLE p) :
    (slowModel D t).GeometryComplexityLE p := by
  refine ⟨hD.1,hD.2.1,hD.2.2.1,fun i j k => ?_⟩
  exact hD.2.2.2 ⟨i.val / (t+1), by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega), add_mul, one_mul]
    omega⟩ j k

theorem slowModel_lattice (D : RationalFilteredNilmanifold L s d) (t : ℕ) :
    (slowModel D t).lattice ≤ D.lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (hL := (slowModel D t).filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro g hg
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hg
  exact hx

open Finset

abbrev wt (_ : Unit) := (1 : ℕ)

variable {t : ℕ}

abbrev Log (L : Type*) [AddCommGroup L] [Module ℚ L] := VectorPolynomial Unit ℚ L

abbrev valAt (f : Log L) (n : ℕ) : L :=
  VectorPolynomial.eval (fun _ => (n : ℚ)) f

def atN {F : NilpotentLieFiltration L s} (f : F.PolynomialOrbit wt) (n : ℕ) : F.Group :=
  F.polynomialOrbitEval wt (fun _ => (n : ℤ)) f

@[simp] theorem atN_coord {F : NilpotentLieFiltration L s}
    (f : F.PolynomialOrbit wt) (n : ℕ) : (atN f n).coord = valAt f.log n := by
  simp only [atN,NilpotentLieFiltration.polynomialOrbitEval_coord,Int.cast_natCast,valAt]

abbrev Degree (i : ℕ) (f : Log L) : Prop := VectorPolynomial.DegreeLE wt i f

theorem adapted_slow (F : NilpotentLieFiltration L s) {t : ℕ}
    {f : Log L} (h : Degree t f) : (slow F t).Adapted wt f := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  intro a
  rcases le_or_gt (Finsupp.weight wt a) t with ht | ht
  · rw [slow_top F (Nat.le_succ_of_le ht)]
    trivial
  · rw [h a ht]
    exact Submodule.zero_mem _

theorem adapted_real_slow (F : NilpotentLieFiltration L s) {t : ℕ}
    {f : Log (ℝ ⊗[ℚ] L)} (h : Degree t f) :
    (slow F t).realification.Adapted wt f := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  exact (slow F.realification t |>.adapted_iff_coefficients wt f).mp
    (adapted_slow F.realification h)

theorem degree_mono {f : Log L} (h : Degree s f) (hst : s ≤ t) : Degree t f :=
  fun α hα => h α (hst.trans_lt hα)

theorem degree_add {f g : Log L} (hf : Degree s f) (hg : Degree s g) :
    Degree s (f+g) := by
  intro α hα
  rw [map_add,Finsupp.add_apply,hf α hα,hg α hα,zero_add]

theorem degree_sub {f g : Log L} (hf : Degree s f) (hg : Degree s g) :
    Degree s (f-g) := by
  intro α hα
  rw [map_sub,Finsupp.sub_apply,hf α hα,hg α hα,zero_sub,neg_zero]

def polyLog (s : ℕ) (a : ℕ → L) : Log L :=
  ∑ i ∈ range (s+1), VectorPolynomial.monomial (Finsupp.single () i) (a i)

theorem degree_polyLog (s : ℕ) (a : ℕ → L) : Degree s (polyLog s a) := by
  classical
  intro α hα
  simp only [polyLog,map_sum,Finsupp.finsetSum_apply]
  refine sum_eq_zero (fun i hi => ?_)
  have hn : Finsupp.single () i ≠ α := by
    rintro rfl
    have : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [Finsupp.weight_single,wt,this.not_gt] at hα
  simp [hn]

theorem valAt_polyLog (s : ℕ) (a : ℕ → L) (n : ℕ) :
    valAt (polyLog s a) n = ∑ i ∈ range (s+1), (n:ℚ)^i • a i := by
  unfold valAt polyLog
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by
    rw [VectorPolynomial.eval_monomial,Finsupp.prod_single_index (by simp)])

theorem eq_polyLog {f : Log L} (hf : Degree s f) :
    f = polyLog s (fun i => VectorPolynomial.coefficients f (Finsupp.single () i)) := by
  classical
  apply VectorPolynomial.coefficients.injective
  ext α
  let j := α ()
  have he : Finsupp.single () j = α := by
    apply Finsupp.ext
    intro u
    cases u
    simp [j]
  rw [polyLog,map_sum,Finsupp.finsetSum_apply,sum_eq_single j]
  · simp [he]
  · intro i _ hi
    have hi' : Finsupp.single () i ≠ α := by
      intro h
      apply hi
      exact (Finsupp.single_eq_same.symm.trans (congrArg (fun t : Unit →₀ ℕ => t ()) h))
    simp [hi']
  · intro hj
    have hj' : s < j := Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hj))
    have ha : s < Finsupp.weight wt α := by
      rw [← he]
      simpa [Finsupp.weight_single,wt]
    simp [he,hf α ha]

end Chowla.Horizontal
end

-- Chowla.Horizontal.Kernel
/-! # One common bounded rational kernel for horizontal elimination -/

noncomputable section

open OAI.Erdos3 Module
open scoped TensorProduct
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {χ : L →ₗ[ℚ] ℚ} {p : ℝ}

def kernel (h : Subdirect.Horizontal χ) : LieSubalgebra ℚ L :=
  { (LinearMap.ker χ) with
    lie_mem' := fun {x y} _ _ => h x y }

theorem kernel_lt (D : RationalFilteredNilmanifold L s d)
    (h : Subdirect.Horizontal χ) (hn : χ ≠ 0) :
    finrank ℚ (kernel h) < d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hv : (LinearMap.ker χ) < ⊤ := lt_top_iff_ne_top.mpr
    (mt LinearMap.ker_eq_top.mp hn)
  have ht := Submodule.finrank_lt_finrank_of_lt hv
  rw [finrank_top,finrank_eq_card_basis D.basis,Fintype.card_fin] at ht
  exact ht

def project (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1) :
    L →ₗ[ℚ] kernel h :=
  (LinearMap.id - χ.smulRight U : L →ₗ[ℚ] L).codRestrict (LinearMap.ker χ) (by
    intro x
    rw [LinearMap.mem_ker]
    simp [hU])

@[simp] theorem project_apply (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1)
    (x : L) : ((project h U hU x : kernel h) : L) = x - χ x • U := rfl

theorem project_real (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1)
    (x : ℝ ⊗[ℚ] L) :
    realificationLieHom (kernel h).incl ((project h U hU).baseChange ℝ x) =
      x - Subdirect.realForm χ x • (1 ⊗ₜ[ℚ] U) := by
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    rw [LinearMap.baseChange_tmul,realificationLieHom_tmul,Subdirect.realForm_tmul]
    change r ⊗ₜ[ℚ] (v - χ v • U) = _
    rw [TensorProduct.tmul_sub,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
      Rat.smul_def,mul_comm,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,add_smul]
    abel

theorem project_span (b : Basis (Fin d) ℚ L) (h : Subdirect.Horizontal χ)
    (U : L) (hU : χ U = 1) :
    Submodule.span ℚ (Set.range (fun i => b i - χ (b i) • U)) = (kernel h).toSubmodule := by
  let P := (kernel h).incl.toLinearMap.comp (project h U hU)
  change Submodule.span ℚ (Set.range (P ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (project h U hU x).property
  · intro x hx
    refine ⟨x,?_⟩
    change x - χ x • U = x
    rw [show χ x = 0 from hx,zero_smul,sub_zero]

theorem pivot (b : Basis (Fin d) ℚ L) (hn : χ ≠ 0)
    (hp : 0 ≤ p) (hc : ∀ i, rationalLogHeight (χ (b i)) ≤ p) :
    ∃ (U : L) (m : ℕ), χ U = 1 ∧ 0 < m ∧ (m : ℝ) ≤ Real.exp (p+1) ∧
      (∀ i, RationalHeightLE (b.repr U i) ⌈Real.exp p⌉₊) ∧
      (fun i => b.repr U i) ∈ denominatorGrid m := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, χ (b i) ≠ 0 := by
    by_contra! he
    exact hn (b.ext (fun i => he i))
  let q := (χ (b i))⁻¹
  have hq : RationalHeightLE q ⌈Real.exp p⌉₊ := by
    have h := rationalHeightLE_ceil_exp (hc i)
    have he := Rat.den_inv_of_ne_zero (inv_ne_zero hi)
    rw [inv_inv] at he
    exact ⟨he ▸ h.2,(Rat.den_inv_of_ne_zero hi).trans_le h.1⟩
  refine ⟨q • b i,q.den,?_,q.den_pos,
    (Nat.cast_le.mpr hq.2).trans (ceil_exp_le_exp_add_one hp),?_,?_⟩
  · simp [q,hi]
  · intro k
    by_cases h : i = k
    · simpa [h] using hq
    · simpa [Finsupp.single_apply,h] using rationalHeightLE_zero (one_le_ceil_exp p)
  · apply (mem_denominatorGrid_iff _ q.den_pos _).mpr
    exact ⟨fun k => if i = k then q.num else 0,fun k => by
      by_cases h : i = k <;> simp [h,Rat.num_div_den]⟩

theorem project_height (b : Basis (Fin d) ℚ L) (hp : 0 ≤ p)
    (hc : ∀ i, rationalLogHeight (χ (b i)) ≤ p)
    {U : L} (hu : ∀ i, RationalHeightLE (b.repr U i) ⌈Real.exp p⌉₊) (i k : Fin d) :
    rationalLogHeight (b.repr (b i - χ (b i) • U) k) ≤ 4*(p+1) := by
  have h : RationalHeightLE (b.repr (b i) k) ⌈Real.exp p⌉₊ := by
    by_cases he : i = k
    · simpa [he] using rationalHeightLE_one (one_le_ceil_exp p)
    · simpa [Finsupp.single_apply,he] using rationalHeightLE_zero (one_le_ceil_exp p)
  rw [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
  apply rationalLogHeight_le_of_height (h.sub ((rationalHeightLE_ceil_exp (hc i)).mul (hu k)))
  have ht := ceil_exp_le_exp_add_one hp
  have h2 : 2 ≤ Real.exp (p+1) := by linarith [Real.add_one_le_exp (p+1)]
  push_cast
  rw [show 4*(p+1)=(p+1+(p+1))+(p+1+(p+1)) by ring,Real.exp_add,Real.exp_add]
  gcongr

def kernelCost (p : ℝ) := (4*(p+1)+3)^11

theorem model (D : RationalFilteredNilmanifold L s d)
    (h : Subdirect.Horizontal χ) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hc : ∀ i, rationalLogHeight (χ (D.basis i)) ≤ p)
    {U : L} (hU : χ U = 1)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈Real.exp p⌉₊) :
    ∃ E : RationalFilteredNilmanifold (kernel h) s (finrank ℚ (kernel h)),
      E.lattice ≤ D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := E.filtration.lowerCentralSeries_eq_bot) (kernel h).incl) ∧
      E.GeometryComplexityLE (kernelCost p) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ 4*(p+1)+1 := by
  obtain ⟨E,_,hl,hg,hb⟩ := Freeze.restricted_model D (kernel h) _
    (project_span D.basis h U hU) (p := 4*(p+1)) (by positivity)
    (hD.mono D (by linarith)) (project_height D.basis hp hc hu)
  exact ⟨E,hl.le,hg,hb⟩

end Chowla.Horizontal
end

-- Chowla.Horizontal.Factor
/-! # Polynomial factorization into one common horizontal kernel

The period representative is already conjugated into the kernel orbit.
No change of lattice is made when passing between residue classes.
-/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct
namespace Chowla.Horizontal
open Subdirect (realForm realForm_tmul)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t : ℕ}
  {χ : L →ₗ[ℚ] ℚ}

/-- The two outer logarithms need no adaptation hypotheses. -/
theorem sandwich (F : NilpotentLieFiltration L s) {f g r : Log L}
    (hf : Degree t f) (hg : Degree t g) (hr : Degree t r) :
    ∃ z : Log L, Degree (s*(t+1)) z ∧ ∀ n,
      valAt z n = ((⟨valAt f n⟩ : F.Group)⁻¹ * ⟨valAt g n⟩ * ⟨valAt r n⟩).coord := by
  let φ := changeStep (slow F t).lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot
  let a := NilpotentLieFiltration.polynomialOrbitOfLog f (adapted_slow F hf)
  let b := NilpotentLieFiltration.polynomialOrbitOfLog g (adapted_slow F hg)
  let c := NilpotentLieFiltration.polynomialOrbitOfLog r (adapted_slow F hr)
  let v := a⁻¹ * b * c
  refine ⟨v.log, v.degreeLE, fun n => ?_⟩
  rw [← atN_coord]
  change (φ (atN v n)).coord = _
  dsimp only [v,atN]
  simp only [map_mul,map_inv]
  simp only [φ,coord_mul,coord_inv,changeStep_coord,
    NilpotentLieFiltration.polynomialOrbitEval_coord,
    a,b,c,NilpotentLieFiltration.polynomialOrbitOfLog_log,Int.cast_natCast,valAt]

def line (F : NilpotentLieFiltration L s) (U : L) (r : ℝ) :
    F.realification.Group := ⟨r • (1 ⊗ₜ[ℚ] U)⟩

@[simp] theorem line_coord (F : NilpotentLieFiltration L s) (U : L) (r : ℝ) :
    (line F U r).coord = r • (1 ⊗ₜ[ℚ] U) := rfl

theorem form_line (F : NilpotentLieFiltration L s) {U : L} (hU : χ U = 1)
    (r : ℝ) : realForm χ (line F U r).coord = r := by
  simp [hU]

theorem form_mul (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (a b : F.realification.Group) :
    realForm χ (a*b).coord = realForm χ a.coord + realForm χ b.coord := by
  by_cases hs : 1 ≤ s
  · exact linearMap_lieBCH_eq_add ((realForm χ).restrictScalars ℚ)
      (Subdirect.realForm_lie h) hs a.coord b.coord
  · obtain rfl : s = 0 := by omega
    have hz (x : ℝ ⊗[ℚ] L) : x = 0 := by
      have he : x ∈ F.realification.layer 1 := by rw [F.realification.one_eq_top]; trivial
      rwa [F.realification.terminal,Submodule.mem_bot] at he
    rw [hz (a*b).coord,hz a.coord,hz b.coord,map_zero,zero_add]

abbrev inclusion (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) t) :
    E.realification.Group →* F.realification.Group :=
  realificationMap (hnil := E.lowerCentralSeries_eq_bot) (hM := F.lowerCentralSeries_eq_bot)
    (kernel h).incl

theorem restrict_log (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) s) {U : L} (hU : χ U = 1)
    {z : Log (ℝ ⊗[ℚ] L)} (hz : Degree t z)
    (he : ∀ n, realForm χ (valAt z n) = 0) :
    ∃ v : (slow E t).realification.PolynomialOrbit wt, ∀ n,
      (inclusion F h (slow E t) (atN v n)).coord = valAt z n := by
  let P := ((project h U hU).baseChange ℝ).restrictScalars ℚ
  let v := NilpotentLieFiltration.polynomialOrbitOfLog _ (adapted_real_slow E (hz.map P))
  refine ⟨v,fun n => ?_⟩
  rw [inclusion,realificationMap_coord,atN_coord]
  change realificationLieHom (kernel h).incl (valAt (VectorPolynomial.map P z) n) = _
  rw [valAt,VectorPolynomial.eval_map]
  change realificationLieHom (kernel h).incl
    ((project h U hU).baseChange ℝ (valAt z n)) = _
  rw [project_real,he,zero_smul,sub_zero]

theorem factor (F : NilpotentLieFiltration L s) (h : Subdirect.Horizontal χ)
    (E : NilpotentLieFiltration (kernel h) s) {U : L} (hU : χ U = 1)
    (g : F.realification.PolynomialOrbit wt) (ht : s ≤ t)
    {r : Log (ℝ ⊗[ℚ] L)} (hr : Degree t r)
    {B : ℕ → ℝ} (hB : ∀ n, valAt r n = B n • (1 ⊗ₜ[ℚ] U)) :
    ∃ v : (slow E (s*(t+1))).realification.PolynomialOrbit wt, ∀ n,
      line F U (realForm χ (atN g n).coord + B n) *
        inclusion F h (slow E (s*(t+1))) (atN v n) = atN g n * line F U (B n) := by
  let Q := ((realForm χ).smulRight ((1:ℝ) ⊗ₜ[ℚ] U)).restrictScalars ℚ
  have hg : Degree t g.log := degree_mono g.degreeLE ht
  have hf := degree_add (hg.map Q) hr
  obtain ⟨z,hz,he⟩ := sandwich F.realification hf hg hr
  have he' (n : ℕ) :
      valAt z n = ((line F U (realForm χ (atN g n).coord + B n))⁻¹ *
        atN g n * line F U (B n)).coord := by
    have hf' : valAt (VectorPolynomial.map Q g.log + r) n =
        (realForm χ (atN g n).coord + B n) • (1 ⊗ₜ[ℚ] U) := by
      rw [valAt,map_add,VectorPolynomial.eval_map,atN_coord,add_smul,← hB]
      rfl
    rw [he,hf',hB]
    simp only [coord_mul,coord_inv,line_coord,atN_coord]
  have hzero (n : ℕ) : realForm χ (valAt z n) = 0 := by
    rw [he',form_mul F h,form_mul F h,coord_inv,map_neg,form_line F hU,form_line F hU]
    ring
  obtain ⟨v,hv⟩ := restrict_log F h E hU hz hzero
  refine ⟨v,fun n => ?_⟩
  rw [NilpotentLieBCHGroup.ext ((hv n).trans (he' n)),mul_assoc,← mul_assoc,
    mul_inv_cancel,one_mul]

end Chowla.Horizontal
end

-- Chowla.Horizontal.Period
/-! # The lattice correction on each integer residue -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

def intVal (A : ℕ) (D : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ range (A+1), D j * (n:ℤ)^j

theorem intVal_cast (A : ℕ) (D : ℕ → ℤ) (n : ℕ) :
    (intVal A D n : ℝ) = rightEval A D n := by
  simp [intVal,rightEval,coeffEval]

def rep (A : ℕ) (D : ℕ → ℤ) (m M b : ℕ) : ℝ :=
  ((intVal A D b % (M:ℤ) : ℤ) : ℝ) / m

theorem rep_le (A : ℕ) (D : ℕ → ℤ) {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (b : ℕ) : |rep A D m M b| ≤ M := by
  have h : 0 < (M:ℤ) := by exact_mod_cast hM
  have hp : (0:ℝ) ≤ ((intVal A D b % (M:ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg (intVal A D b) h.ne'
  have hb : ((intVal A D b % (M:ℤ) : ℤ) : ℝ) < M := by
    exact_mod_cast Int.emod_lt_of_pos (intVal A D b) h
  rw [rep,abs_of_nonneg (by positivity)]
  exact (div_le_self hp (by exact_mod_cast hm)).trans hb.le

theorem rep_diff (A : ℕ) (D : ℕ → ℤ) {m w n b : ℕ} (hm : 0 < m)
    (hb : n % (w*m) = b) :
    ∃ z : ℤ, rep A D m (w*m) b - rightEval A D n / m = (w:ℝ)*z := by
  let M := w*m
  have he : (n:ℤ) ≡ b [ZMOD (M:ℤ)] := by
    rw [Int.natCast_modEq_iff]
    rw [← hb]
    exact (Nat.mod_modEq n M).symm
  have hd : intVal A D n ≡ intVal A D b [ZMOD (M:ℤ)] :=
    Int.ModEq.sum (fun j _ => (he.pow j).mul_left (D j))
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (hd.trans (Int.mod_modEq _ _).symm)
  have hz' := congrArg (fun z : ℤ => (z : ℝ)) hz
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at hz'
  refine ⟨z,?_⟩
  rw [rep,← intVal_cast,← sub_div,div_eq_iff (by positivity : (m:ℝ) ≠ 0)]
  refine hz'.trans ?_
  unfold M
  push_cast
  ring

theorem line_mem (D : RationalFilteredNilmanifold L s d) {U : L} {k : ℕ}
    (hu : (fun i => D.basis.repr U i) ∈ denominatorGrid k) (z : ℤ) :
    line D.filtration U ((↑(D.grid*k):ℝ)*z) ∈ D.realLattice := by
  obtain ⟨w,hw⟩ := hu
  let c : ℚ := (↑(D.grid*k):ℚ)*z
  let x : D.filtration.Group := ⟨c • U⟩
  have hx : D.basis.equivFun x.coord ∈ scaledIntegerGrid D.grid := by
    refine ⟨fun i => z * w i, ?_⟩
    funext i
    change D.basis.repr (c • U) i = (D.grid:ℚ)*↑(z*w i)
    have hw' : (k:ℚ)*D.basis.repr U i = w i := hw i
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,Int.cast_mul,← hw']
    unfold c
    push_cast
    ring
  have hx' := D.inner_grid hx
  change (⟨D.basis.equivFun.symm (D.basis.equivFun x.coord)⟩ : D.filtration.Group) ∈
    D.lattice at hx'
  rw [LinearEquiv.symm_apply_apply] at hx'
  refine Subgroup.mem_map.mpr ⟨x,hx',?_⟩
  apply NilpotentLieBCHGroup.ext
  change (1:ℝ) ⊗ₜ[ℚ] (c • U) = (↑(D.grid*k)*z:ℝ) • ((1:ℝ) ⊗ₜ[ℚ] U)
  rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Rat.smul_def,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one,mul_one]
  simp [c]

/-- The rational term in the logarithm is the only residue-dependent
correction on the right. -/
theorem right_log (A : ℕ) (D : ℕ → ℤ) (m : ℕ) (b : ℝ) (U : L) :
    ∃ r : Log (ℝ ⊗[ℚ] L), Degree A r ∧ ∀ n, valAt r n =
      (b - rightEval A D n / m) • ((1:ℝ) ⊗ₜ[ℚ] U) := by
  let V := (1:ℝ) ⊗ₜ[ℚ] U
  let a : ℕ → ℝ ⊗[ℚ] L := fun i => ((D i:ℝ)/m) • V
  let c : ℕ → ℝ ⊗[ℚ] L := fun _ => b • V
  refine ⟨polyLog 0 c - polyLog A a,
    degree_sub (degree_mono (degree_polyLog 0 c) (Nat.zero_le _)) (degree_polyLog A a),
    fun n => ?_⟩
  change VectorPolynomial.eval (fun _ => (n:ℚ)) (_-_) = _
  rw [map_sub]
  change valAt (polyLog 0 c) n - valAt (polyLog A a) n = _ • V
  rw [valAt_polyLog,valAt_polyLog,sub_smul]
  congr 1
  · simp [c]
  · rw [rightEval,coeffEval,sum_div,Finset.sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_pow,Rat.cast_natCast]
    dsimp only [a]
    rw [smul_smul]
    congr 1
    ring

theorem scalar_log {f : Log (ℝ ⊗[ℚ] L)} {t : ℕ} (hf : Degree t f) (χ : L →ₗ[ℚ] ℚ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ t ∧ ∀ n : ℕ,
      P.eval (n:ℝ) = Subdirect.realForm χ (valAt f n) := by
  let a := fun i => VectorPolynomial.coefficients f (Finsupp.single () i)
  let c := fun i => Subdirect.realForm χ (a i)
  refine ⟨∑ i ∈ range (t+1), Polynomial.C (c i) * Polynomial.X^i,?_,fun n => ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [show f = polyLog t a from eq_polyLog hf,valAt_polyLog,map_sum,Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      ← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_pow,Rat.cast_natCast,map_smul,smul_eq_mul,mul_comm]

end Chowla.Horizontal
end
