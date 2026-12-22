import Mathlib

open Matrix Module
namespace BsdFieldRank
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K : Type*} [Field K]
theorem row_select (M : Matrix ι κ K) :
    ∃ r : Fin M.rank → ι, LinearIndependent K (M.row ∘ r) := by
  obtain ⟨J,f,hf,he,hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective f hf
  have hc : M.rank = Fintype.card J := by
    rw [rank_eq_finrank_span_row,← he,finrank_span_eq_card hi]
  let e := Fintype.equivFinOfCardEq hc.symm
  exact ⟨f ∘ e.symm,hi.comp e.symm e.symm.injective⟩
theorem minor_exists (M : Matrix ι κ K) :
    ∃ (r : Fin M.rank → ι) (c : Fin M.rank → κ), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨r,hr⟩ := row_select M
  let N := (M.submatrix r id).transpose
  have hn : N.rank = M.rank := by
    rw [show N = _ from rfl, rank_transpose]
    exact (LinearIndependent.rank_matrix (M := M.submatrix r id) hr).trans (Fintype.card_fin _)
  obtain ⟨c,hc⟩ := row_select N
  let e := finCongr hn.symm
  refine ⟨r,c ∘ e,?_⟩
  rw [← det_transpose]
  apply IsUnit.ne_zero
  rw [← isUnit_iff_isUnit_det,← linearIndependent_row_iff_isUnit]
  exact hc.comp e e.injective

end BsdFieldRank

theorem Conjectures.Bsd.ClosureRankMap : (by classical exact ∀ {ι K L : Type*} [Fintype ι] [Field K] [Field L] (f : K →+* L) (M : Matrix ι ι K), (M.map f).rank = M.rank) := by
  classical
  intro ι K L _ _ _ f M
  apply le_antisymm
  · obtain ⟨r,c,h⟩ := BsdFieldRank.minor_exists (M.map f)
    have he : (M.submatrix r c).det ≠ 0 := by
      intro hz
      apply h
      change (f.mapMatrix (M.submatrix r c)).det = _
      rw [← f.map_det,hz,map_zero]
    have hl := M.rank_submatrix_le r c
    rwa [Matrix.rank_of_det_ne_zero he, Fintype.card_fin] at hl
  · obtain ⟨r,c,h⟩ := BsdFieldRank.minor_exists M
    have he : ((M.map f).submatrix r c).det ≠ 0 := by
      change (f.mapMatrix (M.submatrix r c)).det ≠ 0
      rw [← f.map_det,map_ne_zero_iff f f.injective]
      exact h
    have hl := (M.map f).rank_submatrix_le r c
    rwa [Matrix.rank_of_det_ne_zero he, Fintype.card_fin] at hl
