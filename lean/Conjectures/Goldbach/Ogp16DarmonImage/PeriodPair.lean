import Conjectures.Goldbach.Ogp16DarmonImage.BlockPair

/-
SPDX-License-Identifier: Apache-2.0
Portions Copyright 2026 Anthropic, PBC
Adapted from New.Shimura.CMTorsion.Gluing and New.Shimura.CMTorsion.Main
by Alpöge et al. with Claude, as simplified by Luke Sernau with Claude,
lsernau/abc-lean at revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Extends Cyc.pair_test and Cyc.controlled_bound to arbitrary stable sublattices.
-/

noncomputable section
namespace Large
open Matrix ProfiniteInt SiegelSpace AbelianVariety Cyc

variable {κ : Type} [Fintype κ] [DecidableEq κ]

open Cyc.Copies in
def BlockPair.zarhin {j j' : Matrix κ κ ℝ} {δ : Matrix κ κ ℤ}
    {D : AddSubgroup (κ → ℤ)} (hom : IsComplexTorusHom j' j δ)
    (det : δ.det ≠ 0) (span : δ.mulVecLin.range = D.toIntSubmodule)
    {E} (Z : ZarhinModel (fromBlocks j 0 0 j') E) :
    BlockPair j Z.periodMatrix.complexStructure D where
  toLatticeTest :=
    (LatticeTest.pair (n := 1) (v := 0) hom ⟨0, mulVec_zero _⟩
      (fun x ↦ ⟨0, δ *ᵥ x, by rw [zero_smul, one_smul, zero_add]⟩)).zarhin Z
  j' := j'
  c := Z.incl * north κ
  d := south κ * Z.proj
  δ := δ
  hc := Z.isComplexTorusHom_incl.mul (north_hom j j')
  hd := (south_hom j j').mul Z.isComplexTorusHom_proj
  hδ := hom
  det := det
  span := span
  dc := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z.proj, Z.proj_mul_incl, Matrix.one_mul,
      LatticeTest.sn]
  p_eq := by
    change Z.incl * (east κ * δ * south κ) * Z.proj =
      Z.incl * east κ * δ * (south κ * Z.proj)
    simp only [Matrix.mul_assoc]

theorem stable_pair {p : ℕ} [NeZero p]
    {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} (hE : IsRiemannForm j E)
    {D : AddSubgroup (κ → ℤ)} (multiple : ∀ a, p • a ∈ D)
    {G : Subgroup (ℂ ≃+* ℂ)}
    (acts : ∀ g ∈ G, ∃ U, IsTorusMarking g j E j E U ∧
      ∀ a ∈ D, ∃ a' ∈ D, MulVecModEq p U a a') :
    ∃ τ : SiegelSpace (PairIndex κ), τ.IsReduced ∧ G ≤ τ.levelStabilizer 1 ∧
      Copies j τ.complexStructure ∧ Nonempty (BlockPair j τ.complexStructure D) := by
  obtain ⟨δ, det, span, stable⟩ := invariant_basis D multiple
  obtain ⟨j', hom⟩ := exists_isComplexTorusHom_of_det_ne_zero j det
  have hE' := hE.comap hom (bijective_mulVec_map_intCast det).1
  obtain ⟨Z⟩ := (hE.fromBlocks hE').nonempty_zarhinModel
  refine ⟨Z.periodMatrix, Z.isReduced, ?_, ?_, ⟨BlockPair.zarhin hom det span Z⟩⟩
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

theorem period_pair {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {d m : ℕ} (degree : Module.finrank ℚ K ≤ d) (A : AbelianVariety K)
    {p : ℕ} [NeZero p] {D : AddSubgroup (A.PeriodIndex → ℤ)}
    (multiple : ∀ a, p • a ∈ D) (H : Subgroup Gal(ℂ/K)) (idx : H.index ∈ Set.Icc 1 m)
    (stable : ∀ σ ∈ H, ∀ a ∈ D, ∃ a' ∈ D, MulVecModEq p (A.tateRepresentation σ) a a') :
    ∃ τ : SiegelSpace (PairIndex A.PeriodIndex), τ.IsReduced ∧
      (τ.levelStabilizer 1).index ∈ Set.Icc 1 (m * d) ∧
      Copies A.periodMap.complexStructure τ.complexStructure ∧
      Nonempty (BlockPair A.periodMap.complexStructure τ.complexStructure D) := by
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  let ι := MulSemiringAction.toRingAut Gal(ℂ/K) ℂ
  have index : (H.map ι).index ∈ Set.Icc 1 (m * d) := by
    rw [Subgroup.index_map, Complex.index_range_toRingAut]
    have hi : (H ⊔ ι.ker).index ∈ Set.Icc 1 m :=
      Subgroup.index_mem_Icc_of_le le_sup_left idx
    exact ⟨Nat.mul_pos hi.1 Module.finrank_pos, Nat.mul_le_mul hi.2 degree⟩
  obtain ⟨τ, red, fixed, copies, T⟩ :
      ∃ τ : SiegelSpace (PairIndex A.PeriodIndex), τ.IsReduced ∧
        H.map ι ≤ τ.levelStabilizer 1 ∧
        Copies A.periodMap.complexStructure τ.complexStructure ∧
        Nonempty (BlockPair A.periodMap.complexStructure τ.complexStructure D) := by
    refine stable_pair f.ample.isRiemannForm multiple ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨A.tateRepresentation σ, f.isTorusMarking σ, stable σ hσ⟩
  exact ⟨τ, red, Subgroup.index_mem_Icc_of_le fixed index, copies, T⟩

end Large
end
