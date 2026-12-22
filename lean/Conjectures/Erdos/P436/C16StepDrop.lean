import Mathlib
import Conjectures.Erdos.P436.C11Lift
import Conjectures.Erdos.P436.C14Freeze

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

-- Chowla.Pair.Slice
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open scoped BigOperators

/-- A nonempty residue class in an interval, indexed from its first point. -/
theorem slice {S : Finset ℕ} {m r : ℕ} (hm : 0 < m)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    (hs : (S.filter fun t => t % m = r).Nonempty) :
    ∃ B n : ℕ, B ∈ S ∧ 0 < n ∧ B + m*(n-1) ∈ S ∧
      S.filter (fun t => t % m = r) = (range n).image (fun i => B+m*i) := by
  let T := S.filter fun t => t % m = r
  let B := T.min' hs
  let C := T.max' hs
  have hb : B ∈ T := T.min'_mem hs
  have hc : C ∈ T := T.max'_mem hs
  have hB := mem_filter.mp hb
  have hC := mem_filter.mp hc
  have hbc : B ≤ C := T.min'_le _ hc
  have hmem (i : ℕ) (hi : i ≤ (C-B)/m) : B+m*i ∈ T := by
    have hu := (Nat.le_div_iff_mul_le hm).mp hi
    rw [mul_comm] at hu
    refine mem_filter.mpr ⟨hS B hB.1 C hC.1 _ (by omega) (by omega),?_⟩
    simpa [Nat.add_mul_mod_self_left] using hB.2
  refine ⟨B,(C-B)/m + 1,hB.1,Nat.succ_pos _,?_,?_⟩
  · simpa only [Nat.add_sub_cancel] using (mem_filter.mp (hmem ((C-B)/m) le_rfl)).1
  ext t
  constructor
  · intro ht
    have hl : B ≤ t := T.min'_le _ ht
    have hu : t ≤ C := T.le_max' _ ht
    have hd : m ∣ t-B := (Nat.modEq_iff_dvd' hl).mp
      (hB.2.trans (mem_filter.mp ht).2.symm)
    refine mem_image.mpr ⟨(t-B)/m,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right hu _))),?_⟩
    rw [Nat.mul_div_cancel' hd]
    omega
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hmem i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- Removing a bounded periodic factor costs only the period; no interval
endpoints are rounded, and the center is in the original interval. -/
theorem strip {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    {ψ F : ℕ → ℂ} (hψ : Function.Periodic ψ m) (hψ' : ∀ i, ‖ψ i‖ ≤ 1)
    {v : ℝ} (hv : 0 < v) (hh : v ≤ ‖∑ i ∈ S, ψ i * F i‖) :
    ∃ B n : ℕ, B ∈ S ∧ 0 < n ∧ B + m*(n-1) ∈ S ∧
      v ≤ m * ‖∑ i ∈ range n, F (B+m*i)‖ := by
  let t (r : ℕ) := ∑ i ∈ S with i % m = r, ψ i * F i
  have eq : ∑ r ∈ range m, t r = ∑ i ∈ S, ψ i * F i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.mod_lt i hm)) _
  obtain ⟨r,_,hr⟩ := exists_max_image (range m) (fun j => ‖t j‖)
    ⟨0,mem_range.mpr hm⟩
  have hvt : v ≤ m * ‖t r‖ := calc
    _ ≤ ‖∑ r ∈ range m, t r‖ := eq.symm ▸ hh
    _ ≤ ∑ j ∈ range m, ‖t j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range m, ‖t r‖ := sum_le_sum hr
    _ = _ := by simp
  have hs : (S.filter fun i => i % m = r).Nonempty := by
    by_contra! h
    simp [t,h] at hvt
    exact hv.not_ge hvt
  obtain ⟨B,n,hB,hn,hC,hT⟩ := slice hm hS hs
  refine ⟨B,n,hB,hn,hC,hvt.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have h₁ : t r = ψ B * ∑ i ∈ range n, F (B+m*i) := by
    unfold t
    rw [hT,sum_image, mul_sum]
    · apply sum_congr rfl
      intro i _
      have h := hψ.nat_mul i B
      rw [Nat.cast_id,mul_comm i m] at h
      rw [h]
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)
  rw [h₁,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hψ' B)

end Chowla.Pair
end
end

-- Chowla.Pair.Adapted
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module

/-- In the product geometry each basis vector carries the weight of the
corresponding basis vector of its own factor. No basis change is needed. -/
theorem adapted {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (w : ∀ i, Fin (d i) → ℕ)
    (hw : ∀ i j, (D i).filtration.layer j =
      Submodule.span ℚ ((D i).basis '' {k | j ≤ w i k})) :
    ∃ W : Fin (Fintype.card (Σ i, Fin (d i))) → ℕ, ∀ j, (pi D).filtration.layer j =
      Submodule.span ℚ ((pi D).basis '' {k | j ≤ W k}) := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let W := fun k => w (e.symm k).1 (e.symm k).2
  refine ⟨W, fun j => ?_⟩
  ext x
  rw [Basis.mem_span_image]
  change x ∈ (NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer j ↔ _
  rw [NilpotentLieFiltration.mem_pi_layer]
  have re (k) : (pi D).basis.repr x k =
      (D (e.symm k).1).basis.repr (x (e.symm k).1) (e.symm k).2 := by
    change (productFinBasis D).repr x k = _
    rw [productFinBasis,Basis.repr_reindex_apply,Pi.basis_repr]
  constructor
  · intro h k hk
    have hx := h (e.symm k).1
    rw [hw,Basis.mem_span_image] at hx
    apply hx
    exact Finsupp.mem_support_iff.mpr ((re k) ▸ Finsupp.mem_support_iff.mp hk)
  · intro h i
    rw [hw,Basis.mem_span_image]
    intro k hk
    have ht : (pi D).basis.repr x (e ⟨i,k⟩) ≠ 0 := by
      rw [re,e.symm_apply_apply]
      exact Finsupp.mem_support_iff.mp hk
    have ha : j ≤ W (e ⟨i,k⟩) := h (Finsupp.mem_support_iff.mpr ht)
    unfold W at ha
    rw [e.symm_apply_apply] at ha
    exact ha

end Chowla.Pair
end
end

-- Chowla.StepDrop.Affine
/-! # Affine pullback for univariate filtered groups

The indexing variable is rational. This lets us undo the restriction of
a polynomial factorization to a progression as an exact group identity. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators TensorProduct

namespace Chowla.StepDrop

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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Statement
/-! # The univariate central-direction subgroup criterion -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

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

end Chowla.StepDrop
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

namespace Chowla.StepDrop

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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Through
/-! # Transport of the central-character obstruction through a rational subgroup and quotient -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.StepDrop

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

end Chowla.StepDrop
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

namespace Chowla.StepDrop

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
    Small D (Chowla.StepDrop.through φ ψ K) (((p+2)^4+2)^4) := by
  obtain ⟨v,hv,hv'⟩ := hK
  let u := Sum.elim k (B ∘ v)
  have hspan : Submodule.span ℚ (Set.range (φ.toLinearMap ∘ u)) =
      (Chowla.StepDrop.through φ ψ K).toSubmodule := by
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

end Chowla.StepDrop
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

namespace Chowla.StepDrop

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

end Chowla.StepDrop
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

namespace Chowla.StepDrop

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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Frozen
/-! # Restriction of the observable to the intermediate group -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct NNReal

namespace Chowla.StepDrop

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
    (hf : letI := E.metricSpace
          letI := D.metricSpace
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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Sample
/-! # Interval averages and their frozen subprogressions -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped BigOperators TensorProduct

namespace Chowla.StepDrop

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
    (h : Chowla.Freeze.Conclusion T b H ℓ (Real.exp p)) :
    ∃ a r : D.RealGroup, Chowla.Freeze.Bounded D a (Real.exp p) ∧
      Chowla.Freeze.Rational D r (Real.exp p) ∧
      Hit (Chowla.Freeze.sample D T.observable b a r) H p := by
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
    S.eval (fun _ => i) = Chowla.Freeze.sample D T.observable
      (push E.filtration D.filtration φ hφ Y) a r i := by
  change S.observable (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval wt
    (fun _ => (i:ℤ)) ((Q.filtration.realification.polynomialOrbitCoordinates wt).symm
      (traj Q S)))) = _
  rw [ht,push_eval]
  unfold Chowla.Freeze.sample Chowla.Freeze.valAt
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,push_eval]
  exact ho _

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.TransportCost
/-! # Uniform bounds for linear transport of group polynomials -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Matrix

namespace Chowla.StepDrop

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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Outer
/-! # Uniform product bounds for the two outer factors -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.StepDrop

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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Refilter
/-! # A rational subgroup model for the middle of a biased nilsequence -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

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

end Chowla.StepDrop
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

namespace Chowla.StepDrop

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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.LinCoeff
/-! # Exact coefficients of the inverse progression pullback -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.StepDrop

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
  conv_lhs => rw [Chowla.OrbitNet.univariate_sum _ hp]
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

end Chowla.StepDrop
end
end
