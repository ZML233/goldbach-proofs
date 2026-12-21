import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseWeight

namespace BoxSingle
open Finset
open scoped Classical
noncomputable section

def mark (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) {ι : Type} [DecidableEq ι]
    (deg : ι → ℕ) (S : Finset ι) : ℝ :=
  let U := S.filter (fun x => dY < (deg x : ℝ) / n)
  let V := S \ U
  if (∑ x ∈ U, (deg x : ℝ) / n) ∈ Set.Ico l e ∧ V.Nonempty ∧
      (∑ x ∈ V, (deg x : ℝ) / n) ≤ R/2 then
    ((∑ x ∈ U, (deg x : ℝ) / n) - 425/1000) * (2 * lam (∑ x ∈ V, deg x))
  else 0

lemma mark_bound (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ)
    (hl : 0 < l) (he : e < 1/2) (hb : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1)
    {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |mark l e dY R lam n deg S| ≤ 1 := by
  have hterm (t : ℝ) (ht : t ∈ Set.Ico l e) (j : ℕ) :
      |(t-425/1000) * (2 * lam j)| ≤ 1 := by
    have ht' : |t-425/1000| ≤ 1/2 := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hj : 0 ≤ 2 * lam j := mul_nonneg (by norm_num) (hb j).1
    have hj' : 2 * lam j ≤ 2 := by linarith [(hb j).2]
    rw [abs_mul, abs_of_nonneg hj]
    exact (mul_le_mul ht' hj' hj (by norm_num)).trans_eq (by norm_num)
  dsimp only [mark]
  split
  next h => exact hterm _ h.1 _
  next => norm_num

lemma mark_map (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) {ι η : Type}
    [DecidableEq ι] [DecidableEq η] (f : ι → η) (deg : η → ℕ)
    (S : Finset ι) (hf : Function.Injective f) :
    mark l e dY R lam n (deg ∘ f) S = mark l e dY R lam n deg (S.image f) := by
  have hmass (A : Finset ι) :
      (∑ x ∈ A.image f, (deg x : ℝ) / n) = ∑ x ∈ A, (deg (f x) : ℝ) / n :=
    Finset.sum_image hf.injOn
  have hdeg (A : Finset ι) : (∑ x ∈ A.image f, deg x) = ∑ x ∈ A, deg (f x) :=
    Finset.sum_image hf.injOn
  simp only [mark, Function.comp_apply, filter_image, ← image_sdiff _ _ hf,
    image_nonempty, hmass, hdeg]

lemma mark_supp (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) {ι : Type} [DecidableEq ι]
    (deg : ι → ℕ) (S : Finset ι) (h : mark l e dY R lam n deg S ≠ 0) :
    (∑ x ∈ S, (deg x : ℝ) / n) ∈ Set.Icc l (e+R) := by
  dsimp only [mark] at h
  split at h
  next ht =>
    let U := S.filter (fun x => dY < (deg x : ℝ) / n)
    have hU : (∑ x ∈ U, (deg x : ℝ) / n) ∈ Set.Ico l e := ht.1
    have hV : (∑ x ∈ S \ U, (deg x : ℝ) / n) ≤ R/2 := ht.2.2
    have hV0 : 0 ≤ ∑ x ∈ S \ U, (deg x : ℝ) / n :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hUS : U ⊆ S := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hUS]
    exact ⟨by linarith only [hU.1, hV0], by linarith only [hU.2, hV, hV0]⟩
  next => exact (h rfl).elim

end
end BoxSingle
