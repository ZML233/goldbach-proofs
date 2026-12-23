import Conjectures.Goldbach.Ogp15Cyclic.CycBase

/-
SPDX-License-Identifier: Apache-2.0
The marking argument uses Lib.Abelian.Galois.{Action,Zarhin,TorsionField}
and Lib.LinearAlgebra.BaseChange.ClosedSubgroup from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al.
Copyright 2026 Anthropic, PBC. See the MerelAllDimensions root notices.
Here the triviality of the marking at every level yields equivariance for
all integral complex-linear endomorphisms on the original torus.
-/

noncomputable section

namespace Cyc
open Matrix ProfiniteInt SiegelSpace

variable {K : Type} [Field K] [Algebra K ℂ] (A : AbelianVariety K)

/-- An integral matrix acts on the quotient by the period lattice. -/
theorem matrix_on_points (z : Matrix A.PeriodIndex A.PeriodIndex ℤ) :
    ∃ e : A.points (algebraMap K ℂ) →+ A.points (algebraMap K ℂ),
      ∀ x, e (A.expRealCoord x) = A.expRealCoord (z.map (↑) *ᵥ x) := by
  obtain ⟨r,hr⟩ := A.expRealCoord_surjective.hasRightInverse
  let E (p) := A.expRealCoord (z.map (↑) *ᵥ r p)
  have he (x) : E (A.expRealCoord x) = A.expRealCoord (z.map (↑) *ᵥ x) := by
    unfold E
    rw [← AddMonoidHom.sub_mem_ker_iff, A.ker_expRealCoord, ← mulVec_sub]
    apply mulVec_mem_intVectors
    rw [← A.ker_expRealCoord, AddMonoidHom.sub_mem_ker_iff]
    exact hr _
  refine ⟨AddMonoidHom.mk' E ?_, he⟩
  intro p q
  obtain ⟨x, rfl⟩ := A.expRealCoord_surjective p
  obtain ⟨y, rfl⟩ := A.expRealCoord_surjective q
  rw [← map_add, he, he, he, mulVec_add, map_add]

private theorem fixes_field (σ : Gal(ℂ/K)) (hσ : ∀ t : ℂ, IsAlgebraic K t → σ t = t)
    (N : ℕ) [NeZero N] : σ ∈ (A.torsionField N).fixingSubgroup := by
  apply AbelianVariety.mem_fixingSubgroup_torsionField.mpr
  intro P hP
  apply AbelianVariety.smul_eq_self_iff.mpr
  intro U hU hp s
  exact hσ _ (AbelianVariety.isIntegral_pointValue hP hU hp s).isAlgebraic

private theorem marking_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {w : Matrix ι ι ProfiniteInt}
    (hl : ∀ (N : ℕ) [NeZero N], w.map (reduce N) = 1) : w = 1 := by
  apply ext_map_reduce
  intro N hN
  simpa using hl N

private theorem on_model {κ : Type} [Fintype κ] [DecidableEq κ]
    {j : Matrix κ κ ℝ} {E z : Matrix κ κ ℤ} (Z : ZarhinModel j E)
    (hz : IsComplexTorusHom j j z) {σ : ℂ ≃+* ℂ} {w}
    (hw : IsMarking σ Z.periodMatrix Z.periodMatrix w) (hw1 : w = 1)
    {x y : κ → ℝ}
    (hxy : IsConjugatePoint σ Z.periodMatrix Z.periodMatrix w
      (Z.incl.map (↑) *ᵥ x) (Z.incl.map (↑) *ᵥ y)) :
    IsConjugatePoint σ Z.periodMatrix Z.periodMatrix w
      (Z.incl.map (↑) *ᵥ (z.map (↑) *ᵥ x)) (Z.incl.map (↑) *ᵥ (z.map (↑) *ᵥ y)) := by
  have hm := (Z.isComplexTorusHom_incl.mul hz).mul Z.isComplexTorusHom_proj
  have comm : w * (Z.incl * z * Z.proj).map (Int.cast : ℤ → ProfiniteInt) =
      (Z.incl * z * Z.proj).map (Int.cast : ℤ → ProfiniteInt) * w := by
    rw [hw1, one_mul, mul_one]
  have hc := hxy.mulVec hw hm hm comm
  simp only [map_mul_intCast, ← mulVec_mulVec, Z.proj_mulVec_incl_mulVec] at hc
  exact hc

/-- Automorphisms fixing the algebraic numbers have the identity marking.
The inclusion and projection return the assertion to the given variety. -/
theorem matrix_commutes {z : Matrix A.PeriodIndex A.PeriodIndex ℤ}
    (hz : IsComplexTorusHom A.periodMap.complexStructure A.periodMap.complexStructure z)
    (σ : Gal(ℂ/K)) (hσ : ∀ t : ℂ, IsAlgebraic K t → σ t = t)
    {x y : A.PeriodIndex → ℝ} (hxy : σ • A.expRealCoord x = A.expRealCoord y) :
    σ • A.expRealCoord (z.map (↑) *ᵥ x) = A.expRealCoord (z.map (↑) *ᵥ y) := by
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  obtain ⟨w, hw, action, level⟩ := f.exists_isMarking σ
  have hw1 : w = 1 := marking_one fun N _ => level N (fixes_field A σ hσ N)
  exact (action _ _).mp (on_model f.zarhinModel hz hw hw1 ((action x y).mpr hxy))

/-- There is no nonzero real-linear map with image in the period lattice. -/
theorem matrix_of_point_scalar {z : Matrix A.PeriodIndex A.PeriodIndex ℤ} (m : ℤ)
    (hm : ∀ x, A.expRealCoord (z.map (↑) *ᵥ x) = m • A.expRealCoord x) :
    z = m • (1 : Matrix A.PeriodIndex A.PeriodIndex ℤ) := by
  have he : z.map (Int.cast : ℤ → ℝ) = m • (1 : Matrix A.PeriodIndex A.PeriodIndex ℝ) := by
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_forall_mulVec_mem_intVectors
    intro x
    rw [sub_mulVec, smul_mulVec, one_mulVec, ← A.ker_expRealCoord,
      AddMonoidHom.sub_mem_ker_iff, map_zsmul, hm]
  ext i j
  have hh := congrFun₂ he i j
  by_cases hij : i = j <;> simp [hij] at hh ⊢ <;> exact_mod_cast hh

theorem mat_scalar {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (A : AbelianVariety K)
    (h : PointScalar A) : MatScalar A.periodMap.complexStructure := by
  intro z hz
  obtain ⟨e,he⟩ := matrix_on_points A z
  have equivariant : ∀ σ : Gal(ℂ/K), (∀ t : ℂ, IsAlgebraic K t → σ t = t) →
      ∀ x, σ • e x = e (σ • x) := by
    intro σ hσ p
    obtain ⟨x, rfl⟩ := A.expRealCoord_surjective p
    obtain ⟨y, hy⟩ := A.expRealCoord_surjective (σ • A.expRealCoord x)
    rw [he, ← hy, he]
    exact matrix_commutes A hz σ hσ hy.symm
  obtain ⟨m,hm⟩ := h e equivariant
  exact ⟨m, matrix_of_point_scalar A m fun x => (he x).symm.trans (hm _)⟩

end Cyc
end
