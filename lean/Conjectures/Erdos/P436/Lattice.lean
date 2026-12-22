import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0055
import Conjectures.Erdos.ProgressionsPort.G0123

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

-- OAI.Combinatorics.Progressions.Lattices.SourceLatticeCover
noncomputable section
namespace OAI
namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped Matrix
namespace RationalFilteredNilmanifold

theorem exists_intrinsic_source_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {s t d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∃ Λ : Subgroup D.filtration.Group,
        Λ ≤ D.lattice ∧ (Λ.subgroupOf D.lattice).Characteristic ∧
        (Λ.subgroupOf D.lattice).Normal ∧ (Λ.subgroupOf D.lattice).FiniteIndex ∧
        (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          (D.withLattice Λ N hN hin hout).GeometryComplexityLE ((p + C) ^ C) ∧
          Λ ≤ E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ) := by
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 2) ^ 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 2 * R ^ 2 + (R + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ s t d e D E φ p hp hD hE hφ
  classical
  let A := LinearMap.toMatrix D.basis E.basis φ.toLinearMap
  have hAb : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power A hp 1
      (by simpa only [Fintype.card_fin] using hE.1)
      (by simpa only [Fintype.card_fin] using hD.1)
    intro i j
    have h := ((rationalLogHeight_le_iff _ p).mp (hφ i j)).2
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact h.trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  let N₀ := E.grid * matrixDenominator A
  let Λ₀ := E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ)
  have hN₀ : 0 < N₀ := Nat.mul_pos E.grid_pos (matrixDenominator_pos A)
  have hgrid : scaledIntegerGrid N₀ ⊆ bchSubgroupCoordinates D.basis Λ₀ := by
    rw [bchSubgroupCoordinates_comap_ofSteps
      (hL := D.filtration.lowerCentralSeries_eq_bot) D.basis E.basis φ E.lattice]
    intro x hx
    exact E.inner_grid (matrix_mulVec_fine_grid A E.grid hx)
  let r := p + (p + 2) ^ 3
  have hpr : p ≤ r := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hr : 0 ≤ r := hp.trans hpr
  have hN₀b : (N₀ : ℝ) ≤ Real.exp r := by
    rw [show (N₀ : ℝ) = (E.grid : ℝ) * matrixDenominator A by exact Nat.cast_mul _ _]
    exact (mul_le_mul hE.2.1 hAb (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hNb, hin, hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice Λ₀
      D.grid N₀ D.grid_pos hN₀ D.inner_grid D.outer_grid hgrid hr
      (by simpa only [Fintype.card_fin] using hD.1.trans hpr)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpr)) hN₀b
  have htotal : r + 2 * r ^ 2 + (r + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := by nlinarith [sq_nonneg r, sq_nonneg (r + 2)]
  have hiC : 2 * r ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg (r + 2)]
  have hgC : (r + 2) ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg r]
  exact ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hiC),
    N, hN, hin, hout,
    D.withLattice_geometry Λ N hN hin hout hD (hpr.trans hrC)
      (hNb.trans (Real.exp_le_exp.mpr hgC)), htarget⟩

end RationalFilteredNilmanifold
end Erdos3
end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearMapIntegralCover
noncomputable section
namespace OAI
namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_intrinsic_integral_model_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ (B : ℕ) (Λ : Subgroup D.filtration.Group) (hB : 0 < B)
        (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ)
        (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B),
        (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ Λ ≤ D.lattice ∧
        bchSubgroupCoordinates D.basis Λ = scaledIntegerGrid B ∧
        (D.withLattice Λ B hB hin hout).GeometryComplexityLE ((p + C) ^ C) := by
  obtain ⟨c, _, hcover⟩ := exists_integral_grid_subgroup_exp s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (X + 1 + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD
  have hp1 : p ≤ p + 1 := by linarith
  have hbud : p + (p + 1 + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcC : (p + 1 + c) ^ c ≤ (p + C) ^ C := by linarith
  have hpC : p ≤ (p + C) ^ C := by
    have hn : 0 ≤ (p + 1 + c) ^ c := by positivity
    linarith
  obtain ⟨B, Λ, hB, _, hBb, hΛ, hcoords⟩ :=
    hcover D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid ⌈Real.exp p⌉₊
      (p + 1) D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) D.inner_grid
      (by linarith) (by simpa only [Fintype.card_fin] using hD.1.trans hp1)
      (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr hp1))
  have hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ := hcoords.symm.le
  have hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B := by
    rw [hcoords]
    exact fun _ hx => scaledIntegerGrid_mem_denominatorGrid B B hx
  have hBC : (B : ℝ) ≤ Real.exp ((p + C) ^ C) := hBb.trans (Real.exp_le_exp.mpr hcC)
  exact ⟨B, Λ, hB, hin, hout, hBC, hΛ, hcoords,
    D.withLattice_geometry Λ B hB hin hout hD hpC hBC⟩

end Erdos3.RationalFilteredNilmanifold
end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeRationalRepresentatives
noncomputable section
namespace OAI
namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_intrinsic_rational_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : D.RealGroup, (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q →
          (∃ r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = r * γ) ∧
          (∃ r : D.RealGroup,
            (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
            ∃ γ ∈ D.realLattice, g = γ * r) := by
  obtain ⟨a, _, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨b, _, hclosure⟩ := exists_real_bch_rational_closure s
  let X : Polynomial ℕ := Polynomial.X
  let P := (2 * X + 1 + Polynomial.C a) ^ a + (2 * X + 1 + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p hp hD q hq hqp
  let t := 2 * p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp t := (ceil_exp_le_exp_add_one hp).trans
    (Real.exp_le_exp.mpr (by dsimp [t]; linarith))
  have hd : (Fintype.card (Fin d) : ℝ) ≤ t := by
    simpa only [Fintype.card_fin] using hD.1.trans hpt
  have hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hprod : ((q * D.grid : ℕ) : ℝ) ≤ Real.exp t := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hqp hD.2.1 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [t]; linarith)
  obtain ⟨m, hm, hmb, _, hmul, _⟩ := hclosure D.basis H t
    D.filtration.lowerCentralSeries_eq_bot ht hd hH hc (q * D.grid)
    (Nat.mul_pos hq D.grid_pos) hprod
  have hsum : (t + a) ^ a + (t + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (t + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg b)) _)).trans hsum
  have hbC : (t + b) ^ b ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (pow_nonneg (add_nonneg ht (Nat.cast_nonneg a)) _)).trans hsum
  have hright (g : D.RealGroup) (hg : (D.basis.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid q) :
      ∃ r : D.RealGroup,
        (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
        (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m ∧
        ∃ γ ∈ D.realLattice, g = r * γ := by
    obtain ⟨r, hr, γ, hγ, heq⟩ := hrep D.basis D.filtration.lowerCentralSeries_eq_bot
      D.lattice D.grid H t D.grid_pos D.inner_grid hc ht hd hH
      (hD.2.1.trans (Real.exp_le_exp.mpr hpt)) g
    have hγgrid := realification_subgroup_grid D.basis D.lattice D.grid D.outer_grid
      γ⁻¹ (D.realLattice.inv_mem hγ)
    have hrgrid : (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m := by
      have h := hmul g γ⁻¹
        (realDenominatorGrid_subset_of_dvd hq (dvd_mul_right q D.grid) hg)
        (realDenominatorGrid_subset_of_dvd D.grid_pos (dvd_mul_left D.grid q) hγgrid)
      simpa only [heq, mul_inv_cancel_right] using h
    exact ⟨r, fun i => (hr i).trans (Real.exp_le_exp.mpr haC), hrgrid, γ, hγ, heq⟩
  refine ⟨m, hm, hmb.trans (Real.exp_le_exp.mpr hbC), ?_⟩
  intro g hg
  refine ⟨hright g hg, ?_⟩
  have hginv : (D.basis.baseChange ℝ).equivFun g⁻¹.coord ∈ realDenominatorGrid q := by
    change (D.basis.baseChange ℝ).equivFun (-g.coord) ∈ _
    rw [map_neg]
    exact realDenominatorGrid_neg q hg
  obtain ⟨r, hr, hrgrid, γ, hγ, heq⟩ := hright g⁻¹ hginv
  refine ⟨r⁻¹, ?_, ?_, γ⁻¹, D.realLattice.inv_mem hγ, ?_⟩
  · intro i
    simpa only [coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hr i
  · change (D.basis.baseChange ℝ).equivFun (-r.coord) ∈ _
    rw [map_neg]
    exact realDenominatorGrid_neg m hrgrid
  · have h := congrArg (fun z : D.RealGroup => z⁻¹) heq
    simpa only [inv_inv, mul_inv_rev] using h

end Erdos3.RationalFilteredNilmanifold
end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeModelOrbit
noncomputable section
namespace OAI
namespace Erdos3.RationalFilteredNilmanifold

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s d)

noncomputable def intrinsicModelEquivOfCoordinates
    (h : D.rationalModelCoordinates = E.rationalModelCoordinates) (B : ℕ)
    (hD : bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B)
    (hE : bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid B) : NativeModelEquiv D E where
  toLieEquiv := D.rationalModelEquiv E h
  map_basis := D.rationalModelEquiv_basis E h
  mem_layer n x := D.rationalModelGroupEquiv_mem_layer E h n ⟨x⟩
  mem_lattice := D.rationalModelGroupEquiv_mem_integral_lattice E h D.lattice E.lattice B hD hE

end Erdos3.RationalFilteredNilmanifold
end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AxisCompression
noncomputable section
namespace OAI
namespace Erdos3

open scoped TensorProduct BigOperators

local instance instNativeCyclicModelLieAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    LieRing B.L := B.lie

local instance instNativeCyclicModelAlgebraAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeCyclicModelTopologyAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeCyclicModelTopologicaladdAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeCyclicModelContinuoussmulAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeCyclicModelHausdorffAxisCompression {s N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
    (B : NativeCyclicModel s N p f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

local instance instNativeSampleCorrelationLieAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffAxisCompression {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

theorem exists_intrinsic_inverse_on_cyclic_encoding (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
      (Q : Finset (σ → ℤ)), Q.Nonempty → ∀ (φ : (σ → ℤ) →+ ℤ),
      ReflectsPairSums ((Int.castAddHom (ZMod N)).comp φ) (Q : Set (σ → ℤ)) →
      (∀ x ∈ Q, 0 ≤ φ x ∧ φ x < (N : ℤ)) →
      ∀ {p q : ℝ}, 2 ≤ p → 0 ≤ q → Real.exp (-q) ≤ (Q.card : ℝ) / (N : ℝ) →
      ∀ f : (σ → ℤ) → ℂ, (∀ x ∈ Q, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) Q f →
      ∃ V : NativeSampleCorrelation (fun _ : σ => 1) s ((p + q + C) ^ C) Q id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hinverse⟩ := exists_cyclicNativeInverse_positive s hs
  refine ⟨C, hC, ?_⟩
  intro σ _ _ N _ Q hQ φ hφ hrep p q hp hq hden f hf hGowers
  let ψ : (σ → ℤ) →+ ZMod N := (Int.castAddHom (ZMod N)).comp φ
  let F := imageExtension ψ Q f
  have hF : ∀ y, ‖F y‖ ≤ 1 := imageExtension_norm_le_one ψ Q f hφ.injOn hf
  have hG : Real.exp (-(p + q)) ≤ gowersNorm (s + 1) F :=
    exp_le_gowers_imageExtension s ψ Q hφ f (by simpa only [ZMod.card] using hden) hGowers
  obtain ⟨g, ⟨M⟩, hcorr⟩ := hinverse (by linarith : 2 ≤ p + q) F hF hG
  let T := M.test.linearPullbackHom (fun _ : Unit => φ)
  have heval (x : σ → ℤ) (hx : x ∈ Q) : T.eval x = g (ψ x) := by
    change (M.test.linearPullbackHom (fun _ : Unit => φ)).eval x = g (ψ x)
    rw [RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom, M.eval]
    change M.test.eval (fun _ => φ x) = M.test.eval (fun _ => (((φ x : ZMod N).val) : ℤ))
    simp only [ZMod.val_intCast, Int.emod_eq_of_lt (hrep x hx).1 (hrep x hx).2]
  refine ⟨{
    L := M.L
    dim := M.dim
    model := M.model
    test := T
    complexity := M.complexity
    correlation := ?_ }, ?_⟩
  · have hmean : (𝔼 x ∈ Q, f x * star (T.eval x)) =
        (𝔼 x ∈ Q, f x * star (g (ψ x))) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [heval x hx]
    change Real.exp (-((p + q + C) ^ C)) ≤ ‖𝔼 x ∈ Q, f x * star (T.eval x)‖
    rw [hmean]
    exact hcorr.trans (norm_expect_imageExtension_mul_le ψ Q hQ hφ.injOn f (fun y => star (g y)))
  · exact M.norm

end Erdos3
end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerBoxInverse
/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Originally adapted to version 4.35 and ported here to version 4.36.
-/

noncomputable section

namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

local instance instNativeSampleCorrelationLieNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffNativeIntegerBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

theorem exists_intrinsic_integer_box_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ integerBox T, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ integerBoxGowersNorm T (s + 1) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + n + C) ^ C) (integerBox T) id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨A, _, htransfer⟩ := exists_intrinsic_inverse_on_cyclic_encoding s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((4 * X + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro n T _ p hp f hf hGowers
  have hp0 : 0 ≤ p := by linarith
  have hcost : (p + 4 * (n : ℝ) + A) ^ A ≤ (p + n + C) ^ C := by
    apply (pow_le_pow_left₀ (by positivity)
      (show p + 4 * (n : ℝ) + A ≤ 4 * (p + n) + A by linarith) A).trans
    simpa [X, Polynomial.eval₂_pow] using hbudget (p + n) (by positivity)
  obtain ⟨V, hV⟩ := htransfer (integerBox T) (integerBox_nonempty T) (boxIntegerCode T)
    (boxCyclicCode_reflectsPairSums T) (fun x hx => boxIntegerCode_bounds T x hx)
    hp (by positivity : (0 : ℝ) ≤ 4 * n) (boxCode_density_lower T) f hf hGowers
  exact ⟨V.mono hcost, hV⟩

theorem exists_intrinsic_integer_box_inverse_bounded_dimension (s : ℕ) (hs : 1 ≤ s) (D : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → (n : ℝ) ≤ (p + D) ^ D → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ integerBox T, ‖f x‖ ≤ 1) → Real.exp (-p) ≤ integerBoxGowersNorm T (s + 1) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + C) ^ C) (integerBox T) id f,
        V.test.normBound ≤ 1 := by
  obtain ⟨A, _, hinverse⟩ := exists_intrinsic_integer_box_inverse s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + (X + Polynomial.C D) ^ D + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro n T _ p hp hn f hf hGowers
  have hp0 : 0 ≤ p := by linarith
  have hcost : (p + n + A) ^ A ≤ (p + C) ^ C := by
    apply (pow_le_pow_left₀ (by positivity)
      (show p + (n : ℝ) + A ≤ p + (p + D) ^ D + A by linarith) A).trans
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp0
  obtain ⟨V, hV⟩ := hinverse T hp f hf hGowers
  exact ⟨V.mono hcost, hV⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeTranslatedBoxInverse
/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Originally adapted to version 4.35 and ported here to version 4.36.
-/

noncomputable section

namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

local instance instNativeSampleCorrelationLieNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffNativeTranslatedBoxInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

noncomputable def NativeSampleCorrelation.translateInput {σ : Type*} [Fintype σ] [DecidableEq σ]
    {s : ℕ} {p : ℝ} {Q : Finset (σ → ℤ)} {f : (σ → ℤ) → ℂ}
    (a : σ → ℤ) (V : NativeSampleCorrelation (fun _ : σ => 1) s p Q id (fun x => f (a + x))) :
    NativeSampleCorrelation (fun _ : σ => 1) s p (translateSupport a Q) id f where
  L := V.L
  dim := V.dim
  model := V.model
  test := V.test.translate (fun _ => by decide) (-a)
  complexity := V.complexity
  correlation := by
    change Real.exp (-p) ≤ ‖𝔼 x ∈ Q.image (fun y => a + y),
      f x * star ((V.test.translate (fun _ => by decide) (-a)).eval x)‖
    have hinj : Set.InjOn (fun x : σ → ℤ => a + x) (Q : Set (σ → ℤ)) :=
      fun _ _ _ _ h => add_left_cancel h
    rw [Finset.expect_image hinj]
    have heq (x : σ → ℤ) : a + x + -a = x := by abel
    simpa only [RationalFilteredNilmanifold.Niltest.eval_translate, heq, id_eq] using V.correlation

theorem NativeSampleCorrelation.translateInput_norm {σ : Type*} [Fintype σ] [DecidableEq σ]
    {s : ℕ} {p : ℝ} {Q : Finset (σ → ℤ)} {f : (σ → ℤ) → ℂ}
    (a : σ → ℤ) (V : NativeSampleCorrelation (fun _ : σ => 1) s p Q id (fun x => f (a + x))) :
    (V.translateInput a).test.normBound = V.test.normBound := rfl

theorem exists_intrinsic_translated_box_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (a : Fin n → ℤ) (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ translatedIntegerBox a T, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) (translatedIntegerBox a T) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + n + C) ^ C)
        (translatedIntegerBox a T) id f, V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hinverse⟩ := exists_intrinsic_integer_box_inverse s hs
  refine ⟨C, hC, ?_⟩
  intro n a T _ p hp f hf hGowers
  have hshift : ∀ x ∈ integerBox T, ‖f (a + x)‖ ≤ 1 := by
    intro x hx
    apply hf
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  rw [translatedIntegerBox_norm_eq] at hGowers
  obtain ⟨V, hV⟩ := hinverse T hp (fun x => f (a + x)) hshift hGowers
  exact ⟨V.translateInput a, hV⟩

theorem exists_intrinsic_translated_box_inverse_bounded_dimension (s : ℕ) (hs : 1 ≤ s) (D : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (a : Fin n → ℤ) (T : Fin n → ℕ) [∀ i, NeZero (T i)]
      {p : ℝ}, 2 ≤ p → (n : ℝ) ≤ (p + D) ^ D → ∀ f : (Fin n → ℤ) → ℂ,
      (∀ x ∈ translatedIntegerBox a T, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) (translatedIntegerBox a T) f →
      ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + C) ^ C)
        (translatedIntegerBox a T) id f, V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hinverse⟩ := exists_intrinsic_integer_box_inverse_bounded_dimension s hs D
  refine ⟨C, hC, ?_⟩
  intro n a T _ p hp hn f hf hGowers
  have hshift : ∀ x ∈ integerBox T, ‖f (a + x)‖ ≤ 1 := by
    intro x hx
    apply hf
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  rw [translatedIntegerBox_norm_eq] at hGowers
  obtain ⟨V, hV⟩ := hinverse T hp hn (fun x => f (a + x)) hshift hGowers
  exact ⟨V.translateInput a, hV⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerIntervalInverse
/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Originally adapted to version 4.35 and ported here to version 4.36.
-/

noncomputable section

namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

local instance instNativeSampleCorrelationLieNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffNativeIntegerIntervalInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

theorem exists_intrinsic_integer_interval_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (a : ℤ) (L : ℕ) [NeZero L] {p : ℝ}, 2 ≤ p →
      ∀ f : ℤ → ℂ, (∀ x ∈ Finset.Ico a (a + L), ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico a (a + L)) f →
      ∃ V : NativeSampleCorrelation (fun _ : Unit => 1) s ((p + C) ^ C)
        (Finset.Ico a (a + L)) (fun x _ => x) f, V.test.normBound ≤ 1 := by
  obtain ⟨C, hC, hbox⟩ := exists_intrinsic_translated_box_inverse_bounded_dimension s hs 1
  refine ⟨C, hC, ?_⟩
  intro a L _ p hp f hf hGowers
  have hdim : (1 : ℝ) ≤ (p + (1 : ℕ)) ^ (1 : ℕ) := by norm_num; linarith
  have hcap : ∀ x ∈ translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L), ‖f (x 0)‖ ≤ 1 := by
    intro x hx
    apply hf
    exact Finset.mem_Ico.mpr ((mem_translatedIntegerBox _ _ _).mp hx 0)
  have hnorm : Real.exp (-p) ≤ finiteSupportGowersNorm (s + 1)
      (translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L)) (fun x => f (x 0)) := by
    rw [oneDimensionalBox_norm]
    exact hGowers
  obtain ⟨V, hV⟩ := hbox (fun _ : Fin 1 => a) (fun _ => L) hp (by simpa only [Nat.cast_one] using hdim)
    (fun x => f (x 0)) hcap hnorm
  let A : Fin 1 → ((Unit → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x (), map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨{
    L := V.L
    dim := V.dim
    model := V.model
    test := V.test.linearPullbackHom A
    complexity := V.complexity
    correlation := ?_ }, hV⟩
  have hh := V.correlation
  change Real.exp (-((p + C) ^ C)) ≤ ‖finiteCorrelation
    (translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => L)) (fun x => f (x 0)) V.test.eval‖ at hh
  rw [oneDimensionalBox_correlation] at hh
  simpa only [finiteCorrelation, RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom, A,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk] using hh

end Erdos3

end

end OAI
end
