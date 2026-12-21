import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

theorem Conjectures.ArxivProblems.CoverReadermass : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
∀ (H : Finset (Finset (Fin n))) (read : Finset (Fin n) → Finset (Fin n)) (x : ℝ),
0 < x → x < 1 → (∀ Y, read Y ⊆ Y) →
(∑ X ∈ S.filter (fun X => ¬hit H X), x^X.card*(1-x)^(n-X.card) *
 (∑ Y ∈ S.filter (fun Y => read Y = X), (x/(1-x))^(Y.card-X.card))) ≤ 1) := by
  intro n U S hit H read x hx hx' hr
  letI := Classical.propDecidable
  let w (Y : Finset (Fin n)) := x^Y.card * (1-x)^(n-Y.card)
  have total : (∑ Y ∈ S, w Y) = 1 := by
    simpa [S, U, w, add_sub_cancel] using Finset.sum_pow_mul_eq_add_pow x (1-x) U
  have into : ∀ Y ∈ S, read Y ∈ S := fun Y _ =>
    Finset.mem_powerset.mpr (Finset.subset_univ _)
  have partition := Finset.sum_fiberwise_of_maps_to into w
  have hy : 0 < 1-x := sub_pos.mpr hx'
  conv => rhs; rw [← total, ← partition]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun X => ¬ hit H X) S) ?_)
  · apply Finset.sum_le_sum
    intro X hX
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro Y hY
    obtain ⟨hY',rfl⟩ := Finset.mem_filter.mp hY
    have le := Finset.card_le_card (hr Y)
    have le' : Y.card ≤ n := by simpa [U] using Finset.card_le_card (Finset.mem_powerset.mp hY')
    unfold w
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hy _)]
    have e : n - (read Y).card = (n-Y.card) + (Y.card - (read Y).card) := (Nat.sub_add_sub_cancel le' le).symm
    rw [e, pow_add, show x^Y.card = x^(read Y).card * x^(Y.card - (read Y).card) by
      rw [← pow_add, Nat.add_sub_of_le le]]
    exact le_of_eq (by ring)
  · intro X _ _
    exact Finset.sum_nonneg (fun Y _ => mul_nonneg (pow_nonneg hx.le _) (pow_nonneg hy.le _))

