import Conjectures.Goldbach.Ogp15Cyclic.CycModel

/-
SPDX-License-Identifier: Apache-2.0
Portions Copyright 2026 Anthropic, PBC
Adapted from the work of Alpöge et al. with Claude, as simplified by Luke Sernau with Claude
in lsernau/abc-lean at revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Source module New.Shimura.CMTorsion.Gluing. See the package entry for acknowledgments.
-/


noncomputable section
namespace Cyc
open Matrix Module ProfiniteInt SiegelSpace

variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]

variable {n : ℕ}

theorem invariant_basis [NeZero n] (D : AddSubgroup (κ → ℤ))
    (multiple : ∀ a, n • a ∈ D) :
    ∃ δ : Matrix κ κ ℤ, δ.det ≠ 0 ∧ δ.mulVecLin.range = D.toIntSubmodule ∧
      ∀ U : Matrix κ κ ProfiniteInt,
        (∀ a ∈ D, ∃ a' ∈ D, MulVecModEq n U a a') →
          δ.map (↑) ∣ U * δ.map (↑) := by
  obtain ⟨δ, range_eq⟩ := exists_range_mulVecLin_eq D.toIntSubmodule
  have dvd_iff {A} : δ ∣ A ↔ ∀ k, A.col k ∈ D := by
    simp only [dvd_def, exists_eq_mul_iff_forall_col_mem, range_eq]
    rfl
  have δ_dvd : δ ∣ n :=
    dvd_iff.2 fun k ↦ by simpa only [← nsmul_one] using! multiple ((1 : Matrix κ κ ℤ).col k)
  have det_ne : δ.det ≠ 0 := det_ne_zero_of_dvd_intCast (NeZero.ne (n : ℤ)) (mod_cast δ_dvd)
  refine ⟨δ, det_ne, range_eq, fun U stable ↦ ?_⟩
  let e : Matrix κ κ ℤ →+* Matrix κ κ ProfiniteInt := (Int.castRingHom _).mapMatrix
  change e δ ∣ U * e δ
  choose a mem image using fun k ↦ stable _ (dvd_iff.1 dvd_rfl k)
  let A := (of a)ᵀ
  have congruent {V} (image : ∀ k, MulVecModEq n V (δ.col k) (a k)) :
      ∃ C, V * e δ = e A + n • C := by
    refine map_reduce_eq_iff.1 (Matrix.ext fun i k ↦ ?_)
    simpa [e, A, Matrix.mul_apply, mulVec, dotProduct] using congrFun (image k) i
  obtain ⟨C, U_eq : U * e δ = e A + n • C⟩ := congruent image
  rw [U_eq]
  have dvd_A : e δ ∣ e A := map_dvd e (dvd_iff.2 mem)
  have dvd_n : e δ ∣ n := by simpa using map_dvd e δ_dvd
  simpa using dvd_A.add (dvd_n.mul_right C)

variable {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {H : Subgroup (ℂ ≃+* ℂ)}

abbrev PairIndex (κ : Type) := Fin 4 × (κ ⊕ κ)

theorem pair_test [NeZero n] (hE : IsRiemannForm j E)
    {v : κ → ℤ} {D : AddSubgroup (κ → ℤ)}
    (mem : v ∈ D)
    (multiple : ∀ a, n • a ∈ D)
    (small : ∀ a ∈ D, ∃ k : ℤ, ∃ y : κ → ℤ, a = k • v + n • y)
    (acts : ∀ g ∈ H, ∃ U, IsTorusMarking g j E j E U ∧
      ∀ a ∈ D, ∃ a' ∈ D, MulVecModEq n U a a') :
    ∃ τ : SiegelSpace (PairIndex κ), τ.IsReduced ∧ H ≤ τ.levelStabilizer 1 ∧
      Copies j τ.complexStructure ∧ Nonempty (LatticeTest j τ.complexStructure n v) := by
  obtain ⟨δ, det, span, stable⟩ := invariant_basis D multiple
  obtain ⟨j', hom⟩ := exists_isComplexTorusHom_of_det_ne_zero j det
  have hE' := hE.comap hom (bijective_mulVec_map_intCast det).1
  obtain ⟨Z⟩ := (hE.fromBlocks hE').nonempty_zarhinModel
  refine ⟨Z.periodMatrix, Z.isReduced, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨U, hU, keep⟩ := acts g hg
    obtain ⟨V, hV⟩ := stable U keep
    have hv := hU.comap hom hom hV
    obtain ⟨M, hM, _⟩ := Z.exists_isMarking (hU.fromBlocks hv)
    exact ⟨M, hM, Subsingleton.elim ..⟩
  · let β := fromBlocks (1 : Matrix κ κ ℤ) 0 0 δ.adjugate
    have hβ : IsComplexTorusHom (fromBlocks j 0 0 j) (fromBlocks j 0 0 j') β := by
      have eq := hom.adjugate det
      unfold IsComplexTorusHom at eq
      simp [IsComplexTorusHom, β, fromBlocks_map, fromBlocks_multiply, eq]
    have hdet : β.det ≠ 0 := by simp [β, Matrix.det_adjugate, det]
    exact ((Copies.double j).isogeny hβ hdet).zarhin Z
  · have hit : ∃ x, δ *ᵥ x = v := span.ge mem
    have bound (x) : ∃ k : ℤ, ∃ y, δ *ᵥ x = k • v + n • y :=
      small _ (span.le ⟨x, rfl⟩)
    exact ⟨(LatticeTest.pair hom hit bound).zarhin Z⟩

end Cyc
