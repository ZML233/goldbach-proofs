import Conjectures.Goldbach.Ogp15Cyclic.MatScalar
import Conjectures.Erdos.MerelSimpleStableCyclic.MoreDefs

/-
SPDX-License-Identifier: Apache-2.0
Uses the period lattice and Galois action from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al.
Copyright 2026 Anthropic, PBC. See the MerelAllDimensions root notices.
Here faithfulness on the period lattice transfers surjectivity and
integral linear independence from endomorphisms of complex points.
-/

noncomputable section
namespace Cyc

open Matrix
variable {K : Type} [Field K] [Algebra K ℂ] (A : AbelianVariety K)

private theorem equivariant_matrix {z : Matrix A.PeriodIndex A.PeriodIndex ℤ}
    (hz : IsComplexTorusHom A.periodMap.complexStructure A.periodMap.complexStructure z)
    {e : A.points (algebraMap K ℂ) →+ A.points (algebraMap K ℂ)}
    (he : ∀ x, e (A.expRealCoord x) = A.expRealCoord (z.map (↑) *ᵥ x))
    (σ : Gal(ℂ/K)) (hσ : ∀ t : ℂ, IsAlgebraic K t → σ t = t) (p) :
    σ • e p = e (σ • p) := by
  obtain ⟨x, rfl⟩ := A.expRealCoord_surjective p
  obtain ⟨y, hy⟩ := A.expRealCoord_surjective (σ • A.expRealCoord x)
  rw [he, ← hy, he]
  exact matrix_commutes A hz σ hσ hy.symm

private theorem matrix_zero {z : Matrix A.PeriodIndex A.PeriodIndex ℤ}
    (h : ∀ x, A.expRealCoord (z.map (↑) *ᵥ x) = 0) : z = 0 := by
  simpa using matrix_of_point_scalar A (z := z) 0 (by simpa using h)

/-- A surjection cannot be annihilated on the left by any nonzero integral matrix. -/
private theorem no_annihilator {z : Matrix A.PeriodIndex A.PeriodIndex ℤ}
    {e : A.points (algebraMap K ℂ) →+ A.points (algebraMap K ℂ)}
    (he : ∀ x, e (A.expRealCoord x) = A.expRealCoord (z.map (↑) *ᵥ x))
    (hs : Function.Surjective e) {R : Matrix A.PeriodIndex A.PeriodIndex ℤ}
    (hr : R * z = 0) : R = 0 := by
  obtain ⟨g,hg⟩ := matrix_on_points A R
  apply matrix_zero A
  intro x
  obtain ⟨p,hp⟩ := hs (A.expRealCoord x)
  obtain ⟨y,rfl⟩ := A.expRealCoord_surjective p
  rw [← hg, ← hp, he, hg, mulVec_mulVec, ← Matrix.map_mul_intCast, hr]
  simp

private theorem combination_zero {ι : Type} [Fintype ι]
    (f : ι → Matrix A.PeriodIndex A.PeriodIndex ℤ)
    (e : ι → A.points (algebraMap K ℂ) →+ A.points (algebraMap K ℂ))
    (he : ∀ i x, e i (A.expRealCoord x) = A.expRealCoord ((f i).map (↑) *ᵥ x))
    (c : ι → ℤ) (hc : ∀ p, (∑ i, c i • e i p) = 0) :
    (∑ i, c i • f i) = 0 := by
  apply matrix_zero A
  intro x
  change A.expRealCoord ((Int.castRingHom ℝ).mapMatrix (∑ i, c i • f i) *ᵥ x) = 0
  rw [map_sum, sum_mulVec, map_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (hc (A.expRealCoord x))
  rw [map_zsmul, smul_mulVec, map_zsmul, he]
  rfl

theorem mat_div {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (A : AbelianVariety K)
    (h : PointDiv A) : MatDiv A.periodMap.complexStructure := by
  intro z hz hn hd
  obtain ⟨e,he⟩ := matrix_on_points A z
  have ne : e ≠ 0 := by
    intro h0
    exact hn (matrix_zero A fun x => by rw [← he, h0]; rfl)
  have hs := h e (equivariant_matrix A hz he) ne
  obtain ⟨v, hv, hvz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  let R : Matrix A.PeriodIndex A.PeriodIndex ℤ := Matrix.of fun _ => v
  have hr : R * z = 0 := by
    ext i j
    exact congrFun hvz j
  have h0 := no_annihilator A he hs hr
  exact hv (funext fun i => congrFun₂ h0 i i)

theorem mat_small {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (A : AbelianVariety K)
    (h : PointSmall A) : MatSmall A.periodMap.complexStructure := by
  intro f hf hind
  let b : Fin (2 * A.dim) ≃ A.PeriodIndex :=
    Fintype.equivOfCardEq (by simp [AbelianVariety.PeriodIndex, two_mul])
  choose e he using fun i => matrix_on_points A (f (b i))
  apply h e (fun i => equivariant_matrix A (hf (b i)) (he i))
  intro c hc
  exact Fintype.linearIndependent_iff.mp (hind.comp b b.injective) c
    (combination_zero A (f ∘ b) e he c hc)

end Cyc
end
