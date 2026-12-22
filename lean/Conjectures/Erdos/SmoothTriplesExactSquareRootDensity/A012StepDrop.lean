import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C076OAI

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.StepDrop.Affine
/-! # Affine pullback for univariate filtered groups

The indexing variable is rational. This lets us undo the restriction of
a polynomial factorization to a progression as an exact group identity. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators TensorProduct

namespace ArrayChowla.StepDrop

abbrev wt : Unit → ℕ := fun _ => 1

def lin (a b : ℚ) (_ : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X ()

theorem lin_weight (a b : ℚ) (i : Unit) : lin a b i ∈ weightedSupportLE wt (wt i) :=
  Submodule.add_mem _ (weightedSupportLE_C _ _ _)
    (weightedSupportLE_mul (weightedSupportLE_C _ 0 _) (weightedSupportLE_X _ ()))

theorem lin_comp (a b c d : ℚ) (i : Unit) :
    MvPolynomial.aeval (R := ℚ) (lin c d) (lin a b i) = lin (a+b*c) (b*d) i := by
  simp only [lin, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  change MvPolynomial.C a + MvPolynomial.C b *
    (MvPolynomial.C c + MvPolynomial.C d * MvPolynomial.X ()) = _
  ring

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}

abbrev PolyGroup (F : NilpotentLieFiltration M s) :=
  (F.adaptedPolynomialFiltration wt).Group

variable (F : NilpotentLieFiltration M s)

def pull (a b : ℚ) : PolyGroup F →* PolyGroup F :=
  (F.polynomialOrbitCoordinates wt).toMonoidHom.comp
    ((F.polynomialOrbitSubstitute (w := wt) (v := wt) (lin a b) (lin_weight a b)).comp
      (F.polynomialOrbitCoordinates wt).symm.toMonoidHom)

@[simp] theorem pull_log (a b : ℚ) (p : PolyGroup F) :
    ((pull F a b p).coord : VectorPolynomial Unit ℚ M) =
      substitute (lin a b) (p.coord : VectorPolynomial Unit ℚ M) := rfl

theorem pull_eval (a : ℤ) (q : ℕ) (p : PolyGroup F) (t : ℤ) :
    F.polynomialOrbitEval wt (fun _ => t)
      ((F.polynomialOrbitCoordinates wt).symm (pull F a q p)) =
    F.polynomialOrbitEval wt (fun _ => a + q * t)
      ((F.polynomialOrbitCoordinates wt).symm p) := by
  apply F.polynomialOrbitSubstitute_eval (w := wt) (v := wt) (lin a q) (lin_weight a q)
  intro i
  simp [lin]

theorem pull_comp (a b c d : ℚ) (p : PolyGroup F) :
    pull F c d (pull F a b p) = pull F (a+b*c) (b*d) p := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change substitute (lin c d) (substitute (lin a b) p.coord.val) = _
  rw [substitute_comp]
  simp only [lin_comp]
  rfl

@[simp] theorem pull_zero_one (p : PolyGroup F) : pull F 0 1 p = p := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  have hlin : lin 0 1 = (fun i => MvPolynomial.X i) := by
    ext i : 1
    cases i
    simp [lin]
  change substitute (lin 0 1) p.coord.val = _
  rw [hlin, substitute_X]

theorem pull_inverse (a b : ℚ) (hb : b ≠ 0) (p : PolyGroup F) :
    pull F (-a / b) b⁻¹ (pull F a b p) = p := by
  have ha : a + b * (-a / b) = 0 := by field_simp; ring
  rw [pull_comp, ha, mul_inv_cancel₀ hb, pull_zero_one]

theorem pull_factorization (a b : ℚ) (hb : b ≠ 0)
    (x y z p : PolyGroup F) (h : x*y*z = pull F a b p) :
    pull F (-a / b) b⁻¹ x * pull F (-a / b) b⁻¹ y * pull F (-a / b) b⁻¹ z = p := by
  rw [← map_mul, ← map_mul, h, pull_inverse F a b hb]

theorem pull_mem (a b : ℚ) (p : PolyGroup F) (S : Submodule ℚ M)
    (hp : ∀ α, coefficients (p.coord : VectorPolynomial Unit ℚ M) α ∈ S) :
    ∀ α, coefficients ((pull F a b p).coord : VectorPolynomial Unit ℚ M) α ∈ S := by
  intro α
  rw [pull_log, coefficients_substitute]
  exact S.sum_mem (fun β _ => S.smul_mem _ (hp β))

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Statement
/-! # The univariate central-direction subgroup criterion -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- A spanning list in the original rational basis. Repetitions and
zero entries permit a fixed length even when the rank drops. -/
def Small (K : LieSubalgebra ℚ L) (p : ℝ) : Prop :=
  ∃ v : Fin d → L, Submodule.span ℚ (Set.range v) = K.toSubmodule ∧
    ∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ p

/-- The middle polynomial is valued in the realification of K. -/
def Inside (K : LieSubalgebra ℚ L) (b : PolyGroup D.filtration.realification) : Prop :=
  ∀ α, coefficients (b.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α ∈
    realificationLieSubalgebra K

/-- Uniform slow and rational costs with an exact identity before evaluating. -/
def Split (g : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ L) (H p : ℝ) :
    Prop :=
  ∃ (E b R : PolyGroup D.filtration.realification) (m : ℕ),
    E*b*R = g ∧
    D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E ∧
    0 < m ∧ (m:ℝ) ≤ Real.exp p ∧ D.filtration.PolynomialRationalGrid D.basis wt m R ∧
    Inside D K b

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- The subgroup cannot contain any central translation for which the
observable is an eigenfunction with nontrivial eigenvalue. -/
def Avoids (T : D.Niltest wt) (K : LieSubalgebra ℚ L) : Prop :=
  ∀ z : D.RealGroup, z.coord ∈ realificationLieSubalgebra K → (∀ x, Commute z x) →
    ∀ u : ℂ, (∀ x, T.observable (z • x) = u * T.observable x) → u = 1

abbrev traj (T : D.Niltest wt) : PolyGroup D.filtration.realification :=
  D.filtration.realification.polynomialOrbitCoordinates wt T.orbit

def Conclusion (T : D.Niltest wt) (H p : ℝ) : Prop :=
  ∃ K : LieSubalgebra ℚ L, Small D K p ∧ Avoids D T K ∧ Split D (traj D T) K H p

def Bias (T : D.Niltest wt) (a : ℤ) (q n : ℕ) (p : ℝ) : Prop :=
  Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => a + (q:ℤ) * i)‖

universe u

/-- Existence statement in degree s with a uniform exponent C. The
dimension, basis heights, stride, translation and density may all vary. -/
def Criterion (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (a : ℤ) (q n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
    |(a:ℝ)| ≤ Real.exp p*H → 0 < q → (q:ℝ) ≤ Real.exp p →
    Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H → Bias D T a q n p →
    Conclusion D T H ((p+C)^C)

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Section
/-! # Rational sections of top-layer quotients

Every linear splitting of a quotient by the last filtered layer is
automatically filtered. Consequently a single controlled rational
splitting lifts all the coefficients, in every degree. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e)

/-- Height of a rectangular matrix between the two chosen rational bases. -/
def MatrixBound (A : L →ₗ[ℚ] M) (p : ℝ) : Prop :=
  ∀ i j, rationalLogHeight (E.basis.repr (A (D.basis i)) j) ≤ p

theorem MatrixBound.mono {A : L →ₗ[ℚ] M} {p r : ℝ}
    (h : MatrixBound D E A p) (hpr : p ≤ r) : MatrixBound D E A r :=
  fun i j => (h i j).trans hpr

theorem exists_section (A : L →ₗ[ℚ] M) (hA : Function.Surjective A)
    {p : ℝ} (hp : 0 ≤ p) (he : (e:ℝ) ≤ p) (h : MatrixBound D E A p) :
    ∃ B : M →ₗ[ℚ] L, Function.RightInverse B A ∧ MatrixBound E D B ((p+3)^5) := by
  obtain ⟨B,hB,hb⟩ := exists_bounded_linear_section D.basis E.basis A hA
    (one_le_ceil_exp p) (fun i j => rationalHeightLE_ceil_exp (h j i))
  refine ⟨B,hB,?_⟩
  intro i j
  apply rationalLogHeight_le_of_height (hb j i)
  have he' : (Fintype.card (Fin e):ℝ) ≤ p+1 := by simp only [Fintype.card_fin]; linarith
  have hcost := rationalSolveHeight_le_budget _ _ (show 0 ≤ p+1 by linarith) he'
    (ceil_exp_le_exp_add_one hp)
  rwa [show p+1+2 = p+3 by ring] at hcost

theorem MatrixBound.apply {A : L →ₗ[ℚ] M} {p : ℝ} (hp : 0 ≤ p) (hd : (d:ℝ) ≤ p)
    (h : MatrixBound D E A p) (x : L)
    (hx : ∀ i, rationalLogHeight (D.basis.repr x i) ≤ p) :
    ∀ j, rationalLogHeight (E.basis.repr (A x) j) ≤ (p+2)^4 :=
  linearMap_coordinate_logHeight D.basis E.basis A hp (by simpa using hd) h x hx

variable (F : NilpotentLieFiltration L (s+1))

abbrev topProjection : L →ₗ⁅ℚ⁆ (L ⧸ F.layerIdeal (s+1)) :=
  lieQuotientMap (F.layerIdeal (s+1))

theorem topProjection_filtered : ∀ j, ∀ x ∈ F.layer j,
    topProjection F x ∈ F.quotientTop.layer j := fun _ x hx => ⟨x,hx,rfl⟩

theorem topSection_filtered (B : (L ⧸ F.layerIdeal (s+1)) →ₗ[ℚ] L)
    (hB : Function.RightInverse B (topProjection F)) :
    ∀ j, ∀ y ∈ F.quotientTop.layer j, B y ∈ F.layer j := by
  intro j y hy
  by_cases hj : j ≤ s+1
  · obtain ⟨x,hx,hxy⟩ := hy
    have hk : B y - x ∈ F.layer (s+1) := by
      apply (lieQuotientMap_eq_zero (F.layerIdeal (s+1)) _).mp
      change topProjection F (B y - x) = 0
      rw [map_sub,hB y]
      exact sub_eq_zero.mpr hxy.symm
    simpa only [sub_add_cancel] using (F.layer j).add_mem (F.antitone hj hk) hx
  · have hy' := F.quotientTop.antitone (le_of_not_ge hj) hy
    rw [F.quotientTop.terminal, Submodule.mem_bot] at hy'
    rw [hy',map_zero]
    exact Submodule.zero_mem _

theorem real_surjective (φ : L →ₗ⁅ℚ⁆ M) (B : M →ₗ[ℚ] L)
    (hB : Function.RightInverse B φ) : Function.Surjective (realificationLieHom φ) :=
  (linearMap_baseChange_rightInverse φ.toLinearMap B hB).surjective

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Transport
/-! # Polynomial transport across a rational filtered diagram

The linear coefficient transport agrees with the group homomorphism
whenever the rational map preserves brackets. The section of a quotient
only needs to be linear. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace ArrayChowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)

def Filtered (A : L →ₗ[ℚ] M) : Prop := ∀ j, ∀ x ∈ F.layer j, A x ∈ G.layer j

theorem Filtered.baseChange {A : L →ₗ[ℚ] M} (h : Filtered F G A) :
    ∀ j, ∀ x ∈ F.realification.layer j, A.baseChange ℝ x ∈ G.realification.layer j := by
  intro j
  change (F.layer j).baseChange ℝ ≤ ((G.layer j).baseChange ℝ).comap (A.baseChange ℝ)
  rw [← realification_comap]
  exact Submodule.baseChange_mono ℝ (show F.layer j ≤ (G.layer j).comap A from fun _ hx => h j _ hx)

def transport (A : L →ₗ[ℚ] M) (hA : Filtered F G A) (g : PolyGroup F.realification) :
    PolyGroup G.realification :=
  ⟨⟨VectorPolynomial.map ((A.baseChange ℝ).restrictScalars ℚ)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)), by
      intro α
      rw [coefficients_map]
      exact hA.baseChange F G _ _ (g.coord.property α)⟩⟩

theorem transport_coeff (A : L →ₗ[ℚ] M) (hA : Filtered F G A) (g : PolyGroup F.realification)
    (α : Unit →₀ ℕ) :
    coefficients ((transport F G A hA g).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α =
      A.baseChange ℝ (coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) := by
  change coefficients (VectorPolynomial.map ((A.baseChange ℝ).restrictScalars ℚ)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))) α = _
  rw [coefficients_map]
  rfl

def push (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap) :
    PolyGroup F.realification →* PolyGroup G.realification :=
  mapOfSteps
    (hL := (F.realification.adaptedPolynomialFiltration wt).lowerCentralSeries_eq_bot)
    (hM := (G.realification.adaptedPolynomialFiltration wt).lowerCentralSeries_eq_bot)
    (F.realification.filteredPolynomialMap G.realification
      (realLieHomToRat (realificationLieHom φ)) (hφ.baseChange F G) wt)

theorem push_eq (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap) (g : PolyGroup F.realification) :
    push F G φ hφ g = transport F G φ.toLinearMap hφ g := rfl

theorem push_coeff (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (g : PolyGroup F.realification) (α : Unit →₀ ℕ) :
    coefficients ((push F G φ hφ g).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α =
      realificationLieHom φ (coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) :=
  transport_coeff F G φ.toLinearMap hφ g α

theorem push_section (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (B : M →ₗ[ℚ] L) (hB : Filtered G F B) (hr : Function.RightInverse B φ)
    (g : PolyGroup G.realification) :
    push F G φ hφ (transport G F B hB g) = g := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [push_coeff, transport_coeff]
  exact linearMap_baseChange_rightInverse φ.toLinearMap B hr _

theorem push_eval (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (g : PolyGroup F.realification) (x : Unit → ℤ) :
    G.realification.polynomialOrbitEval wt x
      ((G.realification.polynomialOrbitCoordinates wt).symm (push F G φ hφ g)) =
    realificationMap (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
      (F.realification.polynomialOrbitEval wt x
        ((F.realification.polynomialOrbitCoordinates wt).symm g)) := by
  apply NilpotentLieBCHGroup.ext
  exact VectorPolynomial.eval_map (fun i => (x i : ℚ))
    ((φ.toLinearMap.baseChange ℝ).restrictScalars ℚ) (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Outer
/-! # Uniform product bounds for the two outer factors -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace ArrayChowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- The left factor varies slowly on the prescribed scale and the
right factor has a common denominator for every coordinate. -/
def Outer (H p : ℝ) (E R : PolyGroup D.filtration.realification) : Prop :=
  D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E ∧
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ Real.exp p ∧ D.filtration.PolynomialRationalGrid D.basis wt m R

theorem Outer.mono {E R : PolyGroup D.filtration.realification} {p r H : ℝ}
    (h : Outer D H p E R) (hH : 0 < H) (hpr : p ≤ r) : Outer D H r E R := by
  obtain ⟨he,m,hm,hm',hr⟩ := h
  have hb := Real.exp_le_exp.mpr hpr
  exact ⟨D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH) hb _ he,
     m,hm,hm'.trans hb,hr⟩

theorem outer_lattice {p H : ℝ} (hD : D.GeometryComplexityLE p) (hH : 0 < H)
    (z : D.RealGroup) (hz : z ∈ D.realLattice) :
    Outer D H p 1 (D.filtration.realification.adaptedConstantGroupHom wt z) := by
  refine ⟨?_,D.grid,D.grid_pos,hD.2.1,?_⟩
  · intro α i
    change |(D.basis.baseChange ℝ).repr
      (coefficients (0 : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) i| ≤ _
    simp only [map_zero,Finsupp.zero_apply,abs_zero]
    exact div_nonneg (Real.exp_pos _).le (monomialScale_pos _ (fun _ => hH) _).le
  · exact D.filtration.polynomialRationalGrid_constant D.basis wt _ z
      (realification_subgroup_grid D.basis D.lattice D.grid D.outer_grid _ hz)

theorem split_iff {p H : ℝ} {K : LieSubalgebra ℚ L} {g : PolyGroup D.filtration.realification} :
    Split D g K H p ↔ ∃ E b R : PolyGroup D.filtration.realification,
      E * b * R = g ∧ Outer D H p E R ∧ Inside D K b := by
  constructor
  · rintro ⟨E,b,R,m,he,hE,hm,hm',hR,hb⟩
    exact ⟨E,b,R,he,⟨hE,m,hm,hm',hR⟩,hb⟩
  · rintro ⟨E,b,R,he,⟨hE,m,hm,hm',hR⟩,hb⟩
    exact ⟨E,b,R,m,he,hE,hm,hm',hR,hb⟩

universe u

def ProductLaw (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ {p H : ℝ}, 0 ≤ p → 0 < H → D.GeometryComplexityLE p →
    ∀ {E E' R R' : PolyGroup D.filtration.realification},
    Outer D H p E R → Outer D H p E' R' →
    Outer D H ((p+C)^C) (E*E') (R'*R)

theorem product_law (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ ProductLaw.{u} s C := by
  obtain ⟨a,_,hslow⟩ := NilpotentLieFiltration.exists_polynomial_slow_product_bound s 1 2
  obtain ⟨b,_,hrat⟩ := NilpotentLieFiltration.exists_polynomial_rational_product_bound s 2
  let P : Polynomial ℕ := 2*Polynomial.X + 1
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    ((P+Polynomial.C a)^a + (P+Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro L _ _ d D w hw p H hp hH hD E E' R R' h h'
  obtain ⟨hE,m,hm,hmp,hR⟩ := h
  obtain ⟨hE',n,hn,hnp,hR'⟩ := h'
  let r := 2*p+1
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r];linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ r := by simpa only [Fintype.card_fin] using hD.1.trans hpr
  have hu : (Fintype.card Unit:ℝ) ≤ r := by simp only [Fintype.card_unit,Nat.cast_one]; dsimp [r];linarith
  have hsize : (⌈Real.exp p⌉₊:ℝ) ≤ Real.exp r := (ceil_exp_le_exp_add_one hp).trans
    (Real.exp_le_exp.mpr (by dsimp [r];linarith))
  have hbr (i j k) : RationalHeightLE (D.basis.repr ⁅D.basis i,D.basis j⁆ k) ⌈Real.exp p⌉₊ :=
    rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hsum : (r+a)^a + (r+b)^b ≤ (p+C)^C := by
    simpa [P,r,Polynomial.eval₂_pow] using hcost p hp
  have ha : (r+a)^a ≤ (p+C)^C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hb : (r+b)^b ≤ (p+C)^C := (le_add_of_nonneg_left (by positivity)).trans hsum
  have hmn : ((m*n:ℕ):ℝ) ≤ Real.exp r := by
    rw [Nat.cast_mul]
    apply (mul_le_mul hmp hnp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [r];linarith)
  obtain ⟨q,hq,hqp,_,hgrid⟩ := hrat D.filtration D.basis w hw wt (fun _ => Nat.zero_lt_one)
    _ r (one_le_ceil_exp p) hr hd hu hsize hbr (m*n) (Nat.mul_pos hm hn) hmn
  refine ⟨?_,q,hq,hqp.trans (Real.exp_le_exp.mpr hb),?_⟩
  · have he := hslow D.filtration D.basis w hw wt (fun _ => Nat.zero_lt_one)
      _ r (one_le_ceil_exp p) hr hd hu hsize hbr (fun _ => H) (fun _ => hH) [E,E']
      (by simp) (by
        intro x hx
        refine D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH)
          (Real.exp_le_exp.mpr (show p ≤ (r+2)^1 by rw [pow_one];linarith)) _ ?_
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl
        · exact hE
        · exact hE')
    simp only [List.prod_cons,List.prod_nil,mul_one] at he
    exact D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH)
      (Real.exp_le_exp.mpr ha) _ he
  · have he := hgrid [R',R] (by simp) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact D.filtration.polynomialRationalGrid_of_dvd D.basis wt hn (dvd_mul_left _ _) _ hR'
      · exact D.filtration.polynomialRationalGrid_of_dvd D.basis wt hm (dvd_mul_right _ _) _ hR)
    simpa only [List.prod_cons,List.prod_nil,mul_one] using he

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Through
/-! # Transport of the central-character obstruction through a rational subgroup and quotient -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace ArrayChowla.StepDrop

variable {L M N : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N]

/-- Pull back the quotient subgroup and then embed it in the original space. -/
def through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) : LieSubalgebra ℚ L :=
  (K.comap ψ).map φ

theorem real_comap (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) :
    realificationLieSubalgebra (K.comap ψ) =
      (realificationLieSubalgebra K).comap (realificationLieHom ψ) := by
  apply LieSubalgebra.toSubmodule_injective
  exact realification_comap K.toSubmodule ψ.toLinearMap

theorem mem_through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) (x : ℝ ⊗[ℚ] L) :
    x ∈ realificationLieSubalgebra (through φ ψ K) ↔
      ∃ y : ℝ ⊗[ℚ] M, realificationLieHom ψ y ∈ realificationLieSubalgebra K ∧
        realificationLieHom φ y = x := by
  rw [through, realificationLieSubalgebra_map, real_comap]
  rfl

variable {s t r d f : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : NilpotentLieFiltration M t) (Q : RationalFilteredNilmanifold N r f)

abbrev groupMap (φ : M →ₗ⁅ℚ⁆ L) : E.realification.Group →* D.RealGroup :=
  realificationMap (hnil := E.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) φ

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] N)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] N)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] N)] [T2Space (ℝ ⊗[ℚ] N)]

theorem avoids_through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N)
    (hφ : Function.Injective (realificationLieHom φ))
    (hψ : Function.Surjective (realificationLieHom ψ))
    (T : D.Niltest wt) (S : Q.Niltest wt) (a b : D.RealGroup)
    (hobs : ∀ x : E.realification.Group,
      S.observable (QuotientGroup.mk (groupMap Q E ψ x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E φ x * b)))
    (K : LieSubalgebra ℚ N) (hK : Avoids Q S K) :
    Avoids D T (through φ ψ K) := by
  have hinj : Function.Injective (groupMap D E φ) := fun _ _ h =>
    NilpotentLieBCHGroup.ext (hφ (congrArg (fun y : D.RealGroup => y.coord) h))
  have hsurj : Function.Surjective (groupMap Q E ψ) := by
    intro x
    obtain ⟨y,hy⟩ := hψ x.coord
    exact ⟨⟨y⟩, NilpotentLieBCHGroup.ext hy⟩
  intro z hz hcent c hc
  obtain ⟨y,hy,hyz⟩ := (mem_through φ ψ K z.coord).mp hz
  let w : E.realification.Group := ⟨y⟩
  have hw : groupMap D E φ w = z := NilpotentLieBCHGroup.ext hyz
  have hcomm (x : E.realification.Group) : Commute w x := by
    show w*x = x*w
    apply hinj
    rw [map_mul, map_mul, hw, (hcent _).eq]
  refine hK (groupMap Q E ψ w) hy ?_ c ?_
  · intro x
    obtain ⟨v,rfl⟩ := hsurj x
    exact (hcomm v).map _
  · intro x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v,rfl⟩ := hsurj v
    change S.observable (QuotientGroup.mk (groupMap Q E ψ w * groupMap Q E ψ v)) = _
    rw [← map_mul, hobs, hobs, map_mul, hw, ← mul_assoc, (hcent a).eq.symm,
      mul_assoc z a, mul_assoc z]
    exact hc (QuotientGroup.mk (a * groupMap D E φ v * b))

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.TransportCost
/-! # Uniform bounds for linear transport of group polynomials -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Matrix

namespace ArrayChowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e) (A : L →ₗ[ℚ] M)

theorem real_matrix (x : ℝ ⊗[ℚ] L) :
    (E.basis.baseChange ℝ).equivFun (A.baseChange ℝ x) =
      (fun i j => ((LinearMap.toMatrix D.basis E.basis A i j : ℚ):ℝ)) *ᵥ
        ((D.basis.baseChange ℝ).equivFun x) := by
  have h : LinearMap.toMatrix (D.basis.baseChange ℝ) (E.basis.baseChange ℝ) (A.baseChange ℝ) =
      (fun i j => ((LinearMap.toMatrix D.basis E.basis A i j : ℚ):ℝ)) := by
    ext i j
    simp only [LinearMap.toMatrix_apply,linearMap_baseChange_basis]
  have he := LinearMap.toMatrix_mulVec_repr (D.basis.baseChange ℝ) (E.basis.baseChange ℝ)
    (A.baseChange ℝ) x
  rw [h] at he
  exact he.symm

theorem real_slow {p W : ℝ} (hd : (d:ℝ) ≤ p)
    (hA : MatrixBound D E A p) (hW : 0 < W) (x : ℝ ⊗[ℚ] L)
    (hx : ∀ i, |(D.basis.baseChange ℝ).repr x i| ≤ Real.exp p / W) (i : Fin e) :
    |(E.basis.baseChange ℝ).repr (A.baseChange ℝ x) i| ≤ Real.exp (3*p) / W := by
  change |(E.basis.baseChange ℝ).equivFun (A.baseChange ℝ x) i| ≤ _
  rw [real_matrix D E A]
  change |∑ j : Fin d, ((LinearMap.toMatrix D.basis E.basis A i j : ℚ) : ℝ) *
    (D.basis.baseChange ℝ).repr x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, Real.exp p * (Real.exp p / W) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul _ (hx j) (abs_nonneg _) (Real.exp_pos _).le
      let q : ℚ := LinearMap.toMatrix D.basis E.basis A i j
      have hq : q = E.basis.repr (A (D.basis j)) i := LinearMap.toMatrix_apply _ _ _ _ _
      have hheight : rationalLogHeight q ≤ p := by rw [hq]; exact hA j i
      exact (rational_abs_real_le_numerator q).trans ((rationalLogHeight_le_iff _ _).mp hheight).1
    _ = d * (Real.exp p * (Real.exp p / W)) := by simp
    _ ≤ Real.exp p * (Real.exp p * (Real.exp p / W)) := by
      have h := hd.trans (by linarith [Real.add_one_le_exp p] : p ≤ Real.exp p)
      gcongr
    _ = _ := by rw [show 3*p = p+(p+p) by ring, Real.exp_add,Real.exp_add]; ring

variable (hA : Filtered D.filtration E.filtration A)
  (g : PolyGroup D.filtration.realification)

theorem transport_slow {p H : ℝ} (_hp : 0 ≤ p) (hd : (d:ℝ) ≤ p)
    (h : MatrixBound D E A p) (hH : 0 < H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g) :
    E.filtration.PolynomialSlowBound E.basis wt (fun _ => H) (Real.exp (3*p))
      (transport D.filtration E.filtration A hA g) := by
  intro α i
  rw [transport_coeff]
  exact real_slow D E A hd h (monomialScale_pos _ (fun _ => hH) _) _ (hg α) i

theorem transport_grid {p : ℝ} (hp : 0 ≤ p) (hd : (d:ℝ) ≤ p) (he : (e:ℝ) ≤ p)
    (h : MatrixBound D E A p) {m : ℕ} (hm : 0 < m) (hm' : (m:ℝ) ≤ Real.exp p)
    (hg : D.filtration.PolynomialRationalGrid D.basis wt m g) :
    ∃ m' : ℕ, 0 < m' ∧ (m':ℝ) ≤ Real.exp ((p+3)^4) ∧
      E.filtration.PolynomialRationalGrid E.basis wt m'
        (transport D.filtration E.filtration A hA g) := by
  let B := LinearMap.toMatrix D.basis E.basis A
  refine ⟨matrixDenominator B * m,Nat.mul_pos (matrixDenominator_pos B) hm,?_,?_⟩
  · have hB (i j) : RationalHeightLE (B i j) ⌈Real.exp p⌉₊ := by
      rw [show B i j = E.basis.repr (A (D.basis j)) i from LinearMap.toMatrix_apply _ _ _ _ _]
      exact rationalHeightLE_ceil_exp (h j i)
    rw [Nat.mul_comm]
    have hmb := matrixDenominator_allowance_le_exp B m _ hB (show 0 ≤ p+1 by linarith)
      (by simp; linarith) (by simp;linarith)
      (ceil_exp_le_exp_add_one hp) (hm'.trans (Real.exp_le_exp.mpr (by linarith)))
    rwa [show p+1+2=p+3 by ring] at hmb
  · obtain ⟨z,hz⟩ := hg
    have hgrid (α : Unit →₀ ℕ) :
        (E.basis.baseChange ℝ).equivFun
          (coefficients ((transport D.filtration E.filtration A hA g).coord :
            VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α) ∈ realDenominatorGrid (matrixDenominator B*m) := by
      rw [transport_coeff,real_matrix D E A]
      exact real_matrix_denominator_grid B m _ ⟨fun i => z (α,i), funext fun i => congrFun hz (α,i)⟩
    choose v hv using hgrid
    exact ⟨fun t => v t.1 t.2,funext fun t => congrFun (hv t.1) t.2⟩

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Descent
/-! # Descent preserving the entire observable

We use rational reconstruction on the central quotient. For the induction
it is essential to know the pullback identity on every point of the
intermediate group, including the translates of polynomial samples. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace ArrayChowla.StepDrop

universe u v

theorem descent (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {d e t : ℕ} [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
    (D : RationalFilteredNilmanifold L t d) (Q : RationalFilteredNilmanifold M s e)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered D.filtration Q.filtration φ.toLinearMap),
    Function.Surjective φ → Q.lattice ≤ D.lattice.map (mapOfSteps φ) →
    ∀ (T : D.Niltest wt) (p : ℝ), 0 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
    MatrixBound D Q φ.toLinearMap p →
    (∀ k ∈ (groupMap Q D.filtration φ).ker, ∀ x,
      T.observable (QuotientGroup.mk (k*x)) = T.observable (QuotientGroup.mk x)) →
    ∃ S : Q.Niltest wt,
      S.ComplexityLE ((p+C)^C) ∧
      traj Q S = push D.filtration Q.filtration φ hφ (traj D T) ∧
      ∀ x, S.observable (QuotientGroup.mk (groupMap Q D.filtration φ x)) =
        T.observable (QuotientGroup.mk x) := by
  obtain ⟨a,_,hcost⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget
    (((X+1+Polynomial.C a)^a + X)+4)
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ d e t _ _ _ _ _ _ _ _ D Q φ hφ hsurj hcover T p hp hT hQ hm hk
  let H := ⌈Real.exp p⌉₊
  obtain ⟨f,hf,hLip,hn⟩ := exists_lipschitz_realification_reconstruction D.basis Q.basis φ
    hsurj D.lattice Q.lattice hcover D.grid Q.grid H D.grid_pos Q.grid_pos (one_le_ceil_exp p)
    D.outer_grid Q.outer_grid (fun i j => rationalHeightLE_ceil_exp (hm j i))
    (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k)) T.observable hk
    T.lipBound T.normBound T.lipschitz T.norm_le
  let S : Q.Niltest wt := {
    orbit := (Q.filtration.realification.polynomialOrbitCoordinates wt).symm
      (push D.filtration Q.filtration φ hφ (traj D T))
    observable := f
    normBound := T.normBound
    lipBound := rationalReconstructionLipschitzBound s d e H T.lipBound T.normBound
    norm_le := hn
    lipschitz := by
      let : MetricSpace (Q.RealGroup ⧸ Q.lattice.map realificationHom) :=
        realificationQuotientMetricSpace Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
      exact hLip.weaken (by simp only [Fintype.card_fin]; exact le_rfl)
  }
  refine ⟨S,?_,rfl,hf⟩
  let r := (p+1+a)^a
  have hr : 0 ≤ r := by dsimp [r];positivity
  have hbudget' : r+p+4 ≤ (p+C)^C := by
    simpa [r,X,Polynomial.eval₂_pow] using hbudget p hp
  have hL : (T.lipBound:ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT,T.normBound.coe_nonneg]
  have hB : (T.normBound:ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT,T.lipBound.coe_nonneg]
  have hp1 : Real.exp p ≤ Real.exp (p+1) := Real.exp_le_exp.mpr (by linarith)
  have hs : (S.lipBound:ℝ) ≤ Real.exp r := hcost d e H T.lipBound T.normBound (p+1)
    (by linarith) (hT.1.1.trans (by linarith)) (hQ.1.trans (by linarith))
    (ceil_exp_le_exp_add_one hp) (hL.trans hp1) (hB.trans hp1)
  have hsr : (S.lipBound:ℝ) ≤ Real.exp (r+p) := hs.trans (Real.exp_le_exp.mpr (by linarith))
  have hbr : (S.normBound:ℝ) ≤ Real.exp (r+p) := hB.trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨hQ.mono Q (by linarith), (Real.log_le_iff_le_exp (by positivity)).mpr ?_⟩
  calc
    _ ≤ Real.exp (r+p)*4 := by linarith [Real.one_le_exp (add_nonneg hr hp)]
    _ ≤ Real.exp (r+p) * Real.exp 4 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp 4]) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hbudget'

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Refilter
/-! # A rational subgroup model for the middle of a biased nilsequence -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- The output of graded refiltration, before freezing the outer
factors and taking a quotient. The final constant is kept separate
so lattice normalization is allowed in the factorization. -/
structure Refilter (T : D.Niltest wt) (H p : ℝ) where
  M : Type u
  [ring : LieRing M]
  [alg : LieAlgebra ℚ M]
  e : ℕ
  E : RationalFilteredNilmanifold M (s+1) e
  cost : E.GeometryComplexityLE p
  φ : M →ₗ⁅ℚ⁆ L
  filtered : Filtered E.filtration D.filtration φ.toLinearMap
  inj : Function.Injective (realificationLieHom φ)
  embedding : MatrixBound E D φ.toLinearMap p
  invariant : ∀ z ∈ E.filtration.realification.subgroup (s+1), ∀ x : D.Space,
    T.observable (groupMap D E.filtration φ z • x) = T.observable x
  Y : PolyGroup E.filtration.realification
  X : PolyGroup D.filtration.realification
  Z : PolyGroup D.filtration.realification
  κ : D.RealGroup
  lattice : κ ∈ D.realLattice
  outer : Outer D H p X Z
  exactness : X * push E.filtration D.filtration φ filtered Y * Z *
    D.filtration.realification.adaptedConstantGroupHom wt κ = traj D T

instance instRefilterRing {T : D.Niltest wt} {H p : ℝ} (B : Refilter D T H p) :
    LieRing B.M := B.ring

instance instRefilterAlg {T : D.Niltest wt} {H p : ℝ} (B : Refilter D T H p) :
    LieAlgebra ℚ B.M := B.alg

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Lift
/-! # Pullback of the middle group across one quotient

Only the slow and rational factors are lifted linearly. The middle
factor is defined by solving the group identity and therefore has
exactly the required image in the quotient. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace ArrayChowla.StepDrop

universe u

variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e)

theorem transport_outer (A : L →ₗ[ℚ] M) (hA : Filtered D.filtration E.filtration A)
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hd : (d:ℝ) ≤ p) (he : (e:ℝ) ≤ p)
    (h : MatrixBound D E A p) {x z : PolyGroup D.filtration.realification}
    (ho : Outer D H p x z) :
    Outer E H ((p+3)^4) (transport D.filtration E.filtration A hA x)
      (transport D.filtration E.filtration A hA z) := by
  obtain ⟨hx,m,hm,hm',hz⟩ := ho
  refine ⟨?_, transport_grid D E A hA z hp hd he h hm hm' hz⟩
  have hcost : 3*p ≤ (p+3)^4 := by
    have h1 : 3*p ≤ (p+3)^2 := by nlinarith
    exact h1.trans (pow_le_pow_right₀ (by linarith) (by decide))
  exact E.filtration.polynomialSlowBound_mono E.basis wt _ (fun _ => hH)
    (Real.exp_le_exp.mpr hcost) _ (transport_slow D E A hA x hp hd h hH hx)

theorem split_preimage (ψ : L →ₗ⁅ℚ⁆ M) (hψ : Filtered D.filtration E.filtration ψ.toLinearMap)
    (B : M →ₗ[ℚ] L) (hB : Filtered E.filtration D.filtration B)
    (hr : Function.RightInverse B ψ) {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    (hd : (d:ℝ) ≤ p) (he : (e:ℝ) ≤ p) (h : MatrixBound E D B p)
    (y : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ M)
    (hs : Split E (push D.filtration E.filtration ψ hψ y) K H p) :
    Split D y (K.comap ψ) H ((p+3)^4) := by
  obtain ⟨X,b,Z,hx,ho,hb⟩ := (split_iff E).mp hs
  let ρ := transport E.filtration D.filtration B hB
  let m := (ρ X)⁻¹ * y * (ρ Z)⁻¹
  have hm : push D.filtration E.filtration ψ hψ m = b := by
    dsimp only [m,ρ]
    rw [map_mul,map_mul,map_inv,map_inv,push_section _ _ ψ hψ B hB hr,
      push_section _ _ ψ hψ B hB hr,← hx]
    group
  refine (split_iff D).mpr ⟨ρ X,m,ρ Z,?_,transport_outer E D B hB hp hH he hd h ho,?_⟩
  · dsimp only [m]
    group
  · intro α
    rw [real_comap]
    change realificationLieHom ψ (coefficients (m.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) ∈
      realificationLieSubalgebra K
    rw [← push_coeff D.filtration E.filtration ψ hψ m α,hm]
    exact hb α

theorem split_image (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered D.filtration E.filtration φ.toLinearMap)
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hd : (d:ℝ) ≤ p) (he : (e:ℝ) ≤ p)
    (h : MatrixBound D E φ.toLinearMap p)
    (y : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ L)
    (hs : Split D y K H p) :
    Split E (push D.filtration E.filtration φ hφ y) (K.map φ) H ((p+3)^4) := by
  obtain ⟨X,b,Z,hx,ho,hb⟩ := (split_iff D).mp hs
  let f := push D.filtration E.filtration φ hφ
  refine (split_iff E).mpr ⟨f X,f b,f Z,?_,transport_outer D E _ hφ hp hH hd he h ho,?_⟩
  · dsimp only [f]
    rw [← map_mul,← map_mul,hx]
  · intro α
    dsimp only [f]
    rw [realificationLieSubalgebra_map,push_coeff]
    exact ⟨_,hb α,rfl⟩

private theorem sandwich_eq {G : Type*} [Monoid G] (x z : G)
    {X b Z y : G} (he : X*b*Z = y) : x*X*b*(Z*z) = x*y*z := by
  rw [← he]
  simp only [mul_assoc]

theorem split_outer {C : ℕ} (hc : ProductLaw.{u} s C) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hD : D.GeometryComplexityLE p)
    {x y z : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    (ho : Outer D H p x z) (hs : Split D y K H p) : Split D (x*y*z) K H ((p+C)^C) := by
  obtain ⟨X,b,Z,hx,ho',hb⟩ := (split_iff D).mp hs
  have hprod := hc D w hw hp hH hD ho ho'
  exact (split_iff D).mpr ⟨x*X,b,Z*z,sandwich_eq x z hx,hprod,hb⟩

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Small
/-! # Height of the lifted rational subgroup

A section lifts a spanning set of the subgroup in the quotient.
The original top layer supplies the remaining generators. Independent
generators are then selected and padded to the ambient dimension. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open Module
open scoped TensorProduct

namespace ArrayChowla.StepDrop

variable {L M N ι : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N] {s t r d e f : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e) (Q : RationalFilteredNilmanifold N r f)

theorem Small.of_spanning [Fintype ι] {p : ℝ} (hp : 0 ≤ p) (K : LieSubalgebra ℚ L)
    (v : ι → L) (hv : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hh : ∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ p) : Small D K p := by
  classical
  let : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  obtain ⟨κ,a,ha,hspan,hlin⟩ := exists_linearIndependent' ℚ v
  let := Fintype.ofInjective a ha
  have hd : Fintype.card κ ≤ Fintype.card (Fin d) :=
    (hlin.fintype_card_le_finrank).trans_eq (finrank_eq_card_basis D.basis)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hd
  let u := Function.extend j (v ∘ a) (fun _ => 0)
  have hu (i : κ) : u (j i) = v (a i) := j.injective.extend_apply _ _ _
  have hor (i : Fin d) : u i = 0 ∨ ∃ k, u i = v (a k) := by
    by_cases h : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := h
      exact Or.inr ⟨k,hu k⟩
    · exact Or.inl (Function.extend_apply' (f := j) _ _ _ h)
  refine ⟨u,le_antisymm ?_ ?_,?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rcases hor i with h | ⟨k,h⟩
    · rw [h]; exact Submodule.zero_mem _
    · rw [h,← hv]
      exact Submodule.subset_span ⟨_,rfl⟩
  · rw [← hv,← hspan]
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨j k,hu k⟩
  · intro i l
    rcases hor i with h | ⟨k,h⟩
    · simpa [h,rationalLogHeight] using hp
    · rw [h]; exact hh _ _

theorem span_preimage (ψ : M →ₗ⁅ℚ⁆ N) (B : N →ₗ[ℚ] M) (hB : Function.RightInverse B ψ)
    (K : LieSubalgebra ℚ N) (k : ι → M) (v : Fin f → N)
    (hk : ∀ x, ψ x = 0 ↔ x ∈ Submodule.span ℚ (Set.range k))
    (hv : Submodule.span ℚ (Set.range v) = K.toSubmodule) :
    Submodule.span ℚ (Set.range (Sum.elim k (B ∘ v))) = (K.comap ψ).toSubmodule := by
  let V := Submodule.span ℚ (Set.range (Sum.elim k (B ∘ v)))
  have hk' : Submodule.span ℚ (Set.range k) ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i,rfl⟩
  have hB' : K.toSubmodule.map B ≤ V := by
    rw [← hv,Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨Sum.inr j,rfl⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl j =>
      change ψ (k j) ∈ K
      rw [(hk _).mpr (Submodule.subset_span ⟨j,rfl⟩)]
      exact LieSubalgebra.zero_mem _
    | inr j =>
      change ψ (B (v j)) ∈ K.toSubmodule
      rw [hB,← hv]
      exact Submodule.subset_span ⟨j,rfl⟩
  · intro y hy
    have h₁ : y - B (ψ y) ∈ V := hk' ((hk _).mp (by rw [map_sub,hB,sub_self]))
    have h₂ : B (ψ y) ∈ V := hB' ⟨ψ y,hy,rfl⟩
    simpa only [sub_add_cancel] using V.add_mem h₁ h₂

theorem Small.through [Fintype ι] {p : ℝ} (hp : 0 ≤ p)
    (he : (e:ℝ) ≤ p) (hf : (f:ℝ) ≤ p)
    (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (B : N →ₗ[ℚ] M)
    (hφ : MatrixBound E D φ.toLinearMap p) (hB : MatrixBound Q E B p)
    (hsec : Function.RightInverse B ψ)
    (k : ι → M) (hk : ∀ x, ψ x = 0 ↔ x ∈ Submodule.span ℚ (Set.range k))
    (hk' : ∀ i j, rationalLogHeight (E.basis.repr (k i) j) ≤ p)
    (K : LieSubalgebra ℚ N) (hK : Small Q K p) :
    Small D (ArrayChowla.StepDrop.through φ ψ K) (((p+2)^4+2)^4) := by
  obtain ⟨v,hv,hv'⟩ := hK
  let u := Sum.elim k (B ∘ v)
  have hspan : Submodule.span ℚ (Set.range (φ.toLinearMap ∘ u)) =
      (ArrayChowla.StepDrop.through φ ψ K).toSubmodule := by
    rw [Set.range_comp,← Submodule.map_span, span_preimage ψ B hsec K k v hk hv]
    rfl
  have hpr : p ≤ (p+2)^4 := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_self_pow₀ (by linarith) (by decide))
  apply Small.of_spanning D (by positivity) _ _ hspan
  intro i
  apply MatrixBound.apply E D (hp.trans hpr) (he.trans hpr) (hφ.mono E D hpr)
  cases i with
  | inl j => exact fun i => (hk' j i).trans hpr
  | inr j => exact MatrixBound.apply Q E hp hf hB _ (hv' j)

theorem top_span (A : RationalFilteredNilmanifold M (t+1) e) (x : M) :
    topProjection A.filtration x = 0 ↔
      x ∈ Submodule.span ℚ (Set.range (fun j => (A.layerBasis (Fin.last t).castSucc j : M))) := by
  let P := A.filtration.layer (t+1)
  let b := A.layerBasis (Fin.last t).castSucc
  have h : Submodule.span ℚ (Set.range (P.subtype ∘ b)) = P := by
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,P.range_subtype]
  change topProjection A.filtration x = 0 ↔ x ∈ Submodule.span ℚ (Set.range (P.subtype ∘ b))
  rw [h]
  exact lieQuotientMap_eq_zero _ _

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Zero
/-! # Degree zero in the central-direction criterion -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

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

end ArrayChowla.StepDrop
end
end

-- Chowla.AdaptiveStep.Polynomial
/-! # Exact polynomial lift to the refiltered Lie algebra

The graded layer in degree zero may be larger than the chosen subalgebra.
The constant coefficient vanishes by normalization. All other coefficients
therefore lie in the image of the realified inclusion. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace ArrayChowla.AdaptiveStep
open StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (W : LieSubalgebra ℚ F.AssociatedGraded)

abbrev piece (j : ℕ) : Submodule ℝ (ℝ ⊗[ℚ] L) :=
  (F.gradedRefiltrationLayer W j).baseChange ℝ

abbrev inc := (F.gradedRefiltrationSubalgebra W).incl

variable (G : NilpotentLieFiltration (F.gradedRefiltrationSubalgebra W) s)

theorem filtered (hG : G = F.gradedRefiltration W) :
    Filtered G F (inc F W).toLinearMap := by
  subst G
  exact fun j _ hx => F.gradedRefiltrationLayer_le W j hx

theorem mem_layer (hG : G = F.gradedRefiltration W) (j : ℕ)
    (x : ℝ ⊗[ℚ] F.gradedRefiltrationSubalgebra W) :
    x ∈ G.realification.layer j ↔ realificationLieHom (inc F W) x ∈ piece F W j := by
  subst G
  change x ∈ ((F.gradedRefiltrationLayer W j).comap
    (inc F W).toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  rfl

abbrev coords (b : PolyGroup F.realification) :=
  (b.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

theorem in_image (b : PolyGroup F.realification) (h₀ : coefficients (coords F b) 0 = 0)
    (hb : ∀ α, coefficients (coords F b) α ∈ piece F W (Finsupp.weight wt α))
    (α : Unit →₀ ℕ) :
    ∃ y, realificationLieHom (inc F W) y = coefficients (coords F b) α := by
  change coefficients (coords F b) α ∈ realificationLieSubalgebra
    (F.gradedRefiltrationSubalgebra W)
  by_cases h : α = 0
  · rw [h,h₀]
    exact Submodule.zero_mem (piece F W 1)
  have hne : α () ≠ 0 := fun he => h (by apply Finsupp.ext; intro i; cases i; exact he)
  have hpos : 1 ≤ Finsupp.weight wt α := Finsupp.le_weight_of_ne_zero' wt hne
  exact Submodule.baseChange_mono ℝ (F.gradedRefiltrationLayer_antitone W hpos) (hb α)

/-- The inclusion sends the lifted polynomial back to the specified
middle factor as an exact identity in the polynomial group. -/
theorem polynomial_lift (hG : G = F.gradedRefiltration W)
    (b : PolyGroup F.realification) (h₀ : coefficients (coords F b) 0 = 0)
    (hb : ∀ α, coefficients (coords F b) α ∈ piece F W (Finsupp.weight wt α)) :
    ∃ Y : PolyGroup G.realification,
      push G F (inc F W) (filtered F W G hG) Y = b := by
  let f := (realificationLieHom (inc F W)).toLinearMap
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (realificationLieHom_incl_injective _))
  let y := VectorPolynomial.map (g.restrictScalars ℚ) (coords F b)
  have he (α : Unit →₀ ℕ) :
      realificationLieHom (inc F W) (coefficients y α) = coefficients (coords F b) α := by
    rw [show y = VectorPolynomial.map (g.restrictScalars ℚ) (coords F b) from rfl,
      coefficients_map]
    change f (g (coefficients (coords F b) α)) = _
    obtain ⟨u,hu⟩ := in_image F W b h₀ hb α
    rw [← hu]
    exact congrArg f (LinearMap.congr_fun hg u)
  have hy : G.realification.Adapted wt y := by
    apply (G.realification.adapted_iff_coefficients wt y).mpr
    intro α
    rw [mem_layer F W G hG, he]
    exact hb α
  let Y : PolyGroup G.realification := ⟨⟨y,(G.realification.adapted_iff_coefficients wt y).mp hy⟩⟩
  refine ⟨Y, ?_⟩
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [push_coeff]
  exact he α

end ArrayChowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Statement
/-! # Quantitative refiltration for one biased vertical nilsequence -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace ArrayChowla.AdaptiveStep
open StepDrop

universe u

def Refiltration (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (η : L →ₗ[ℚ] ℚ) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p →
    (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
    (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup (s+1) → ∀ x,
      T.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          T.observable x) →
    Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ n →
    Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox 0 (fun _ : Unit => n), T.eval x‖ →
    Nonempty (Refilter D T H ((p+C)^C))

end ArrayChowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Assembly
/-! # Assemble the model for the middle factor

A rational complexity bound on the embedding suffices. It is unnecessary
to put a second topology on the realified subgroup at this stage. -/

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

theorem assemble (T : D.Niltest wt) {H p : ℝ}
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ} (E : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s+1) e)
    (hE : E.filtration = D.filtration.gradedRefiltration W)
    (hc : E.GeometryComplexityLE p)
    (hb : MatrixBound E D (inc D.filtration W).toLinearMap p)
    (hinv : ∀ z : D.RealGroup, z.coord ∈ piece D.filtration W (s+1) →
      ∀ x : D.Space, T.observable (z • x) = T.observable x)
    (X b Z : PolyGroup D.filtration.realification)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (houter : Outer D H p X Z)
    (h₀ : coefficients (coords D.filtration b) 0 = 0)
    (hpiece : ∀ α, coefficients (coords D.filtration b) α ∈
      piece D.filtration W (Finsupp.weight wt α))
    (he : X*b*Z*D.filtration.realification.adaptedConstantGroupHom wt κ = traj D T) :
    Nonempty (Refilter D T H p) := by
  obtain ⟨Y,hY⟩ := polynomial_lift D.filtration W E.filtration hE b h₀ hpiece
  refine ⟨{
    M := D.filtration.gradedRefiltrationSubalgebra W
    e := e
    E := E
    cost := hc
    φ := inc D.filtration W
    filtered := filtered D.filtration W E.filtration hE
    inj := realificationLieHom_incl_injective _
    embedding := hb
    invariant := ?_
    Y := Y
    X := X
    Z := Z
    κ := κ
    lattice := hκ
    outer := houter
    exactness := ?_ }⟩
  · intro z hz
    exact hinv (groupMap D E.filtration (inc D.filtration W) z)
      ((mem_layer D.filtration W E.filtration hE (s+1) z.coord).mp hz)
  · rw [hY]
    exact he

end ArrayChowla.AdaptiveStep
end

-- Chowla.AdaptiveStep.Inputs
/-
The two statements below specialize OpenAI, math/lean at
0a7d702ba75db81ba09de7600adeefcd637588c1. Apache-2.0.
-/

/-! # The normalized family and the rational subgroup model

Isolate the two quantitative inputs to let the dimension-independent
cost calculation use only their statements. The index sets lie in
universe zero. The Lie algebra can have arbitrary universe. -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace ArrayChowla.AdaptiveStep
open StepDrop
open Module NilpotentLieFiltration
universe u

def Factorization (s : ℕ) : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J : Type} {L : Type u} [Fintype σ] [DecidableEq σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (T0 : D.Niltest (fun _ : σ => 1)) (T : J → D.Niltest (fun _ : σ => 1))
      (_hOrbit : ∀ j, (T j).orbit = T0.orbit) (eta : J → L →ₗ[ℚ] ℚ)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, (T j).ComplexityLE p) →
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ p) →
      (∀ j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        (T j).observable (z • x) =
          CircleFourier.character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) *
            (T j).observable x) →
      ∀ (origin : J → σ → ℤ) (lengths : J → σ → ℕ), (∀ j i, 0 < lengths j i) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox (origin j) (lengths j), (T j).eval x‖) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      (∀ j i, Real.exp (-p) * A i ≤ lengths j i) →
      let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
        ⟨⟨T0.orbit.log, T0.orbit.property⟩⟩
      ∃ (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
        (v : Fin d → D.filtration.AssociatedGraded) (m : ℕ) (κ : D.RealGroup)
        (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w W.toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤
          (p + C) ^ C) ∧
        (∀ j x, x ∈ piece D.filtration W s → realifyFunctional (eta j) x = 0) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ κ ∈ D.realLattice ∧
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          piece D.filtration W (Finsupp.weight (fun _ => 1) α)) ∧
        (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
          realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra W))

def Models : Prop :=
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type u} {κ : Type} [LieRing L] [LieAlgebra ℚ L] [Fintype κ]
      {s d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : κ → D.filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = W.toSubmodule) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v i) k) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) s
          (finrank ℚ (D.filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = D.filtration.gradedRefiltration W ∧
        E.lattice = D.lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := (D.filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            (D.filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + C) ^ C) ∧
        ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ (p + C) ^ C

end ArrayChowla.AdaptiveStep
end

-- Chowla.Forbidden.Selection
/-! # Hitting non-coprime products of at most two primes -/

noncomputable section
open Finset
namespace ArrayChowla.Forbidden

variable {P : Finset ℕ}

private lemma coprime_of_avoid (hp : ∀ p ∈ P, Nat.Prime p)
    {B : Finset ℕ} {p q : ℕ} (ha : p ∈ insert 1 P) (hb : q ∈ insert 1 P)
    (hx : p ∈ B) (hy : q ∉ B.erase 1) : Nat.Coprime p q := by
  rcases mem_insert.mp ha with rfl | h
  · exact Nat.coprime_one_left _
  rcases mem_insert.mp hb with rfl | g
  · exact Nat.coprime_one_right _
  apply (Nat.coprime_primes (hp _ h) (hp _ g)).2
  rintro rfl
  exact hy (mem_erase.mpr ⟨(hp _ h).ne_one,hx⟩)

/-- If no two offending products are coprime, the prime factors of any
one offending product hit all of them. The dummy label 1 is never deleted. -/
theorem hit (hp : ∀ p ∈ P, Nat.Prime p) (bad : ℕ → Prop)
    (hex : ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P,
      bad (p*q) → bad (r*s) → Nat.Coprime (p*q) (r*s) → False) :
    ∃ B : Finset ℕ, B.card ≤ 2 ∧ 1 ∉ B ∧
      ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P, r ∉ B → s ∉ B → ¬bad (r*s) := by
  by_cases ha : ∃ p ∈ insert 1 P, ∃ q ∈ insert 1 P, bad (p*q)
  · obtain ⟨p,hp',q,hq,hb⟩ := ha
    let B : Finset ℕ := {p,q}
    refine ⟨B.erase 1,card_erase_le.trans ?_,notMem_erase _ _,?_⟩
    · exact (card_insert_le p {q}).trans (by simp)
    intro r hr s hs hx hy ht
    apply hex p hp' q hq r hr s hs hb ht
    have aux (v : ℕ) (hv : v ∈ insert 1 P) (hu : v ∉ B.erase 1) :
        Nat.Coprime (p*q) v :=
      (coprime_of_avoid hp hp' hv (by simp [B]) hu).mul_left
        (coprime_of_avoid hp hq hv (by simp [B]) hu)
    exact (aux r hr hx).mul_right (aux s hs hy)
  refine ⟨∅,by simp,by simp,?_⟩
  exact fun r hr s hs _ _ ht => ha ⟨r,hr,s,hs,ht⟩

/-- Combine finite lists of forbidden labels for any family of tests on
a pair. A test is allowed to have the label 1 in either place. -/
theorem combine {ι : Type*} (A : Finset ι) {k : ℕ} (f : ι → ℕ → ℕ → Prop)
    (h : ∀ i ∈ A, ∃ B : Finset ℕ, B.card ≤ k ∧ 1 ∉ B ∧
      ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ B → q ∉ B → f i p q) :
    ∃ B : Finset ℕ, B.card ≤ k*A.card ∧ 1 ∉ B ∧
      ∀ i ∈ A, ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ B → q ∉ B → f i p q := by
  classical
  choose! b hb using h
  refine ⟨A.biUnion b,card_biUnion_le.trans ?_,?_,?_⟩
  · exact (sum_le_card_nsmul A _ k (fun i hi => (hb i hi).1)).trans (by
      change A.card*k ≤ k*A.card
      rw [Nat.mul_comm])
  · intro hu
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hu
    exact (hb i hi).2.1 hx
  intro i hi p hp q hq hx hy
  exact (hb i hi).2.2 p hp q hq (fun h' => hx (mem_biUnion.mpr ⟨i,hi,h'⟩))
    (fun h' => hy (mem_biUnion.mpr ⟨i,hi,h'⟩))

end ArrayChowla.Forbidden
end

-- Chowla.Freeze.Comap
/-! # Quantitatively bounded bases for inverse images

In the source and layer bases the preimage is the kernel of the
concatenated matrix, projected to its first coordinates. The projection
is an isomorphism, so its height estimate costs no further determinant.
-/

noncomputable section

noncomputable section
open Module OAI.Erdos3
open scoped Matrix Classical

namespace ArrayChowla.Freeze
variable {ι κ τ L M : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]

private def firstEquiv (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) :
    LinearMap.ker (F.coprod V.subtype) ≃ₗ[ℚ] V.comap F where
  toFun x := ⟨x.val.1, by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    change F x.val.1 ∈ V
    rw [eq_neg_of_add_eq_zero_left hx]
    exact V.neg_mem x.val.2.property⟩
  invFun x := ⟨(x.val,⟨-F x.val,V.neg_mem x.property⟩), by
    apply LinearMap.mem_ker.mpr
    exact add_neg_cancel _⟩
  left_inv x := by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (eq_neg_of_add_eq_zero_right hx).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_kernel (b : Basis ι ℚ M) (e : Basis κ ℚ L) (T : M →ₗ[ℚ] L)
    {H : ℕ} (hH : 1 ≤ H) (hT : ∀ i j, RationalHeightLE (e.repr (T (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H:ℝ) ≤ Real.exp p) :
    ∃ c : Basis (Fin (finrank ℚ (LinearMap.ker T))) ℚ (LinearMap.ker T), ∀ j i,
      (((b.repr (c j : M) i).num.natAbs):ℝ) ≤ Real.exp ((p+2)^7) ∧
      (((b.repr (c j : M) i).den):ℝ) ≤ Real.exp ((p+2)^7) := by
  let A := LinearMap.toMatrix b e T
  have he : LinearMap.ker A.mulVecLin = (LinearMap.ker T).comap b.equivFun.symm.toLinearMap := by
    ext x
    have hx : A *ᵥ x = e.equivFun (T (b.equivFun.symm x)) := by
      simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
        LinearMap.toMatrix_mulVec_repr b e T (b.equivFun.symm x)
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [hx]
    exact e.equivFun.map_eq_zero_iff
  let E := (LinearEquiv.ofEq _ _ he).trans (b.equivFun.symm.ofSubmodule' (LinearMap.ker T))
  obtain ⟨c,hc⟩ := exists_rational_kernel_basis_exp_height A hH
    (by simpa only [A,LinearMap.toMatrix_apply] using hT) hp hd hHp
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ,fun j i => ?_⟩
  have hv : b.repr (E (c (σ.symm j)) : M) i = (c (σ.symm j) : ι → ℚ) i := by
    change b.repr (b.equivFun.symm (c (σ.symm j) : ι → ℚ)) i = _
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp only [Basis.reindex_apply,Basis.map_apply,hv]
  exact hc _ _

theorem exists_comap_basis (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) (b : Basis ι ℚ M)
    (e : Basis κ ℚ L) (a : Basis τ ℚ V)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ i j, RationalHeightLE (e.repr (F (b j)) i) H)
    (ha : ∀ i j, RationalHeightLE (e.repr (a j : L) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H:ℝ) ≤ Real.exp p) :
    ∃ c : Basis (Fin (finrank ℚ (V.comap F))) ℚ (V.comap F), ∀ j i,
      (((b.repr (c j : M) i).num.natAbs):ℝ) ≤ Real.exp ((p+2)^7) ∧
      (((b.repr (c j : M) i).den):ℝ) ≤ Real.exp ((p+2)^7) := by
  have hT : ∀ i j, RationalHeightLE
      (e.repr (F.coprod V.subtype ((b.prod a) j)) i) H := by
    intro i j
    change RationalHeightLE (e.repr (F ((b.prod a) j).1 + (((b.prod a) j).2 : L)) i) H
    cases j with
    | inl j =>
      rw [Basis.prod_apply_inl_fst,Basis.prod_apply_inl_snd,Submodule.coe_zero,add_zero]
      exact hb _ _
    | inr j =>
      rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,map_zero,zero_add]
      exact ha _ _
  obtain ⟨c,hc⟩ := exists_kernel (b.prod a) e (F.coprod V.subtype) hH hT hp hd hHp
  let E := firstEquiv F V
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ,fun j i => ?_⟩
  have hv := hc (σ.symm j) (.inl i)
  rw [Basis.prod_repr_inl] at hv
  simp only [Basis.reindex_apply,Basis.map_apply]
  exact hv

end ArrayChowla.Freeze
end
end

-- Chowla.Freeze.Model
/-! # Controlled intrinsic geometry on any rational Lie subalgebra

Only the generators need bounded heights. Their number can be arbitrary.
The resulting model has the induced filtration and the full inverse image
of the ambient lattice. Its basis has bounded height in the original basis.
-/

noncomputable section

noncomputable section
open Module OAI.Erdos3

namespace ArrayChowla.Freeze

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

theorem restricted_model (D : RationalFilteredNilmanifold L s d)
    (K : LieSubalgebra ℚ L) (v : ι → L)
    (hspan : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i k, rationalLogHeight (D.basis.repr (v i) k) ≤ p) :
    ∃ E : RationalFilteredNilmanifold K s (finrank ℚ K),
      E.filtration = D.filtration.restrictLieSubalgebra K ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := (D.filtration.restrictLieSubalgebra K).lowerCentralSeries_eq_bot)
        K.incl) ∧
      E.GeometryComplexityLE ((p+3)^11) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ p+1 := by
  classical
  let u : ι → K := fun i => ⟨v i, show v i ∈ K.toSubmodule by
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)⟩
  have hu : Submodule.span ℚ (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective K.toSubmodule.subtype_injective
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp]
    exact hspan
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H:ℝ) ≤ Real.exp (p+1) := ceil_exp_le_exp_add_one hp
  have hpp : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have hp1 := hp.trans hpp
  have hd : (Fintype.card (Fin d):ℝ) ≤ p+1 := by
    simpa only [Fintype.card_fin] using hD.1.trans hpp
  obtain ⟨b,N,hN,hNg,hb,hc,hin,hout⟩ :=
    exists_subalgebra_basis_and_grid D.basis K u hu D.lattice hH D.grid_pos
      (fun i k => rationalHeightLE_ceil_exp (hv i k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid hp1 hd hHp (hD.2.1.trans (Real.exp_le_exp.mpr hpp))
  let F := D.filtration.restrictLieSubalgebra K
  have hlayer (i : Fin (s+1)) :
      ∃ c : Basis (Fin (finrank ℚ (F.layer (i.val+1)))) ℚ (F.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (c j : K) k) ≤ (p+1+2)^7 := by
    obtain ⟨c,hh⟩ := exists_comap_basis K.incl.toLinearMap (D.filtration.layer (i.val+1))
      b D.basis (D.layerBasis i) hH (fun k j => hb j k)
      (fun k j => rationalHeightLE_ceil_exp (hD.2.2.2 i j k)) hp1 hd hHp
    exact ⟨c, fun j k => (rationalLogHeight_le_iff _ _).mpr (hh j k)⟩
  choose c hc' using hlayer
  let E : RationalFilteredNilmanifold K s (finrank ℚ K) :=
    { filtration := F
      basis := b
      layerBasis := c
      lattice := D.lattice.comap
        (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have h3 : 1 ≤ p+1+2 := by linarith
  have hbound : p+1 ≤ (p+1+2)^11 :=
    le_trans (by linarith : p+1 ≤ p+1+2) (le_self_pow₀ h3 (by decide))
  have h9 : (p+1+2)^9 ≤ (p+1+2)^11 := pow_le_pow_right₀ h3 (by decide)
  have h7 : (p+1+2)^7 ≤ (p+1+2)^11 := pow_le_pow_right₀ h3 (by decide)
  rw [show p+3 = p+1+2 by linarith]
  exact ⟨E,rfl,rfl,
    ⟨(Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis K)).trans (hd.trans hbound),
      hNg.trans (Real.exp_le_exp.mpr h9),
      fun i j k => (rationalLogHeight_le_iff _ _).mpr (hc i j k),
      fun i j k => (hc' i j k).trans h7⟩,
    fun i k => rationalLogHeight_le_of_height (hb i k) hHp⟩

end ArrayChowla.Freeze
end
end
