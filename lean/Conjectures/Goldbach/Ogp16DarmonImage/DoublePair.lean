import Conjectures.Goldbach.Ogp16DarmonImage.PeriodPair

/-
SPDX-License-Identifier: Apache-2.0
Portions Copyright 2026 Anthropic, PBC
Adapted from New.Shimura.CMTorsion.Gluing and New.Shimura.CMTorsion.Main
by Alpöge et al. with Claude, as simplified by Luke Sernau with Claude,
lsernau/abc-lean at revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Extends Cyc.pair_test and Cyc.controlled_bound to a stable sublattice of the square.
-/

noncomputable section
namespace Large
open Matrix ProfiniteInt SiegelSpace AbelianVariety Cyc

variable {κ : Type} [Fintype κ] [DecidableEq κ]

open Cyc.Copies

-- Taking the first direct summand preserves the actual inclusion and projection.
def BlockPair.first {I : Type} [Fintype I] {j : Matrix κ κ ℝ}
    {J : Matrix I I ℝ} {D : AddSubgroup ((κ ⊕ κ) → ℤ)}
    (T : BlockPair (fromBlocks j 0 0 j) J D) : LatticeTest j J 1 0 := by
  let a := T.a * east κ
  let b := west κ * T.b
  have ha : IsComplexTorusHom j J a := T.ha.mul (east_hom j j)
  have hb : IsComplexTorusHom J j b := (west_hom j j).mul T.hb
  have split : b * a = 1 := by
    dsimp only [b, a]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T.b, T.split, Matrix.one_mul, LatticeTest.we]
  exact
    { a := a
      b := b
      p := a * b
      ha := ha
      hb := hb
      hp := ha.mul hb
      split := split
      lands := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, split, Matrix.one_mul]
      reach := ⟨0, by rw [mulVec_zero, mulVec_zero]⟩
      small := fun x ↦ ⟨0, b *ᵥ ((a * b) *ᵥ x), by rw [zero_smul, one_smul, zero_add]⟩ }

theorem copies_of_square {I : Type} [Fintype I] {j : Matrix κ κ ℝ}
    {J : Matrix I I ℝ} (h : Copies (fromBlocks j 0 0 j) J) : Copies j J := by
  intro z hz
  apply h z
  intro a b ha hb
  apply Cyc.Copies.double j
  intro r t hr ht
  simpa only [Matrix.mul_assoc] using hz _ _ (ha.mul hr) (ht.mul hb)

theorem double_pair {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {d m : ℕ} (degree : Module.finrank ℚ K ≤ d) (A : AbelianVariety K)
    {p : ℕ} [NeZero p] {D : AddSubgroup ((A.PeriodIndex ⊕ A.PeriodIndex) → ℤ)}
    (multiple : ∀ a, p • a ∈ D) (H : Subgroup Gal(ℂ/K)) (idx : H.index ∈ Set.Icc 1 m)
    (stable : ∀ σ ∈ H, ∀ a ∈ D, ∃ a' ∈ D, MulVecModEq p
      (fromBlocks (A.tateRepresentation σ) 0 0 (A.tateRepresentation σ)) a a') :
    ∃ τ : SiegelSpace (PairIndex (A.PeriodIndex ⊕ A.PeriodIndex)), τ.IsReduced ∧
      (τ.levelStabilizer 1).index ∈ Set.Icc 1 (m * d) ∧
      Copies A.periodMap.complexStructure τ.complexStructure ∧
      Nonempty (BlockPair
        (fromBlocks A.periodMap.complexStructure 0 0 A.periodMap.complexStructure)
        τ.complexStructure D) := by
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  let ι := MulSemiringAction.toRingAut Gal(ℂ/K) ℂ
  have index : (H.map ι).index ∈ Set.Icc 1 (m * d) := by
    rw [Subgroup.index_map, Complex.index_range_toRingAut]
    have hi : (H ⊔ ι.ker).index ∈ Set.Icc 1 m :=
      Subgroup.index_mem_Icc_of_le le_sup_left idx
    exact ⟨Nat.mul_pos hi.1 Module.finrank_pos, Nat.mul_le_mul hi.2 degree⟩
  let j := A.periodMap.complexStructure
  let jj := fromBlocks j 0 0 j
  obtain ⟨τ, red, fixed, copies, T⟩ :
      ∃ τ : SiegelSpace (PairIndex (A.PeriodIndex ⊕ A.PeriodIndex)), τ.IsReduced ∧
        H.map ι ≤ τ.levelStabilizer 1 ∧ Copies jj τ.complexStructure ∧
        Nonempty (BlockPair jj τ.complexStructure D) := by
    refine stable_pair (f.ample.isRiemannForm.fromBlocks f.ample.isRiemannForm) multiple ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨_, (f.isTorusMarking σ).fromBlocks (f.isTorusMarking σ), stable σ hσ⟩
  exact ⟨τ, red, Subgroup.index_mem_Icc_of_le fixed index, copies_of_square copies, T⟩

end Large
end
