import Conjectures.TriangleLogSaving.Fb03.Layers

noncomputable section
namespace Rect
open Finset
open Real (log)
open scoped Classical BigOperators

private def schurCol (U X n : ℕ) (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ q ∈ Ioc U (limitQ X), ∑ a ∈ S, atom q n a m

private theorem schur_realize (U X n : ℕ) :
    ∃ S ⊆ P n, ∃ T ⊆ M n, normCut n (tail U X n) = |∑ m ∈ T, schurCol U X n S m| := by
  have hc : (cells n).Nonempty := ⟨(∅,∅), by simp [cells]⟩
  obtain ⟨⟨S,T⟩,hst,he⟩ := exists_mem_eq_sup' hc
    (fun z => |∑ x ∈ z.1 ×ˢ z.2, tail U X n x|)
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  refine ⟨S, mem_powerset.mp hs, T, mem_powerset.mp ht, ?_⟩
  rw [normCut, dite_eq_left hc, he, sum_product, sum_comm]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  exact sum_comm

private theorem schur_sq (U X n : ℕ) (S : Finset ℕ) (m : ℕ) :
    (schurCol U X n S m)^2 =
    ∑ q ∈ Ioc U (limitQ X), ∑ r ∈ Ioc U (limitQ X),
      ∑ a ∈ S, ∑ b ∈ S, atom q n a m * atom r n b m := by
  rw [schurCol, sq, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]

private theorem schur_expand (U X n : ℕ) (S : Finset ℕ) :
    (∑ m ∈ pool X, log m * (schurCol U X n S m)^2) =
    ∑ q ∈ Ioc U (limitQ X), ∑ r ∈ Ioc U (limitQ X),
      ∑ a ∈ S, ∑ b ∈ S, massLine X q r n a b := by
  simp_rw [schur_sq, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  exact sum_comm

private theorem schur_energy {X : ℕ} (U n : ℕ) {S : Finset ℕ} (hs : S ⊆ pool X) :
    (∑ m ∈ pool X, log m * (schurCol U X n S m)^2) ≤ budget U X n := by
  rw [schur_expand, budget]
  refine sum_le_sum fun q _ => sum_le_sum fun r _ => ?_
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ pool X, |massLine X q r n a b| := by
      refine sum_le_sum fun a _ => ?_
      exact (sum_le_sum (fun _ _ => le_abs_self _)).trans
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
      sum_nonneg fun _ _ => abs_nonneg _

private theorem schur_cauchy {X : ℕ} (hx : 1 ≤ log X)
    (hl : ∀ m ∈ pool X, log X ≤ 4*log m) {T : Finset ℕ} (ht : T ⊆ pool X)
    (u : ℕ → ℝ) :
    |∑ m ∈ T, u m|^2 * log X ≤
      (pool X).card * 4 * (∑ m ∈ pool X, log m * (u m)^2) := by
  have hp : 0 ≤ log X := by linarith
  have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) u
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  have hcard : (T.card:ℝ) ≤ (pool X).card := Nat.cast_le.mpr (card_le_card ht)
  have hsum : (∑ m ∈ T, (u m)^2) * log X ≤
      4 * (∑ m ∈ pool X, log m * (u m)^2) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ht ?_)
    · intro m hm
      rw [mul_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl m (ht hm)) (sq_nonneg _)
    · intro m hm _
      have hlog : 0 ≤ log m := by linarith only [hp, hl m hm]
      positivity
  rw [sq_abs]
  refine (mul_le_mul_of_nonneg_right hc hp).trans ?_
  rw [mul_assoc, mul_assoc ((pool X).card:ℝ)]
  exact mul_le_mul hcard hsum (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp)
    (Nat.cast_nonneg _)

theorem cut_bound : CutBound := by
  intro X h U n hn
  obtain ⟨hx,_,_,_,_,he,hl,_⟩ := h
  obtain ⟨hP,hM⟩ := he n hn
  obtain ⟨S,hs,T,ht,heq⟩ := schur_realize U X n
  rw [heq]
  refine (schur_cauchy hx (fun m hm => (hl m hm).2) (ht.trans hM) _).trans ?_
  exact mul_le_mul_of_nonneg_left (schur_energy U n (hs.trans hP)) (by positivity)

end Rect
end
