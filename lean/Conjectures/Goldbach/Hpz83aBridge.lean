import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
open Finset
namespace H83Bridge
def part (x y : ℕ) := range (max x y) \ range (y-x)
theorem size (x y : ℕ) : (part x y).card = x := by
  rw [part, card_sdiff_of_subset (range_mono (by omega)),card_range,card_range]
  omega
theorem overlap (x y : ℕ) : (part x y ∩ part y x).card = min x y := by
  rcases le_total x y with h|h
  · rw [inter_eq_left.mpr, size,min_eq_left h]
    intro i hi
    simp [part] at hi ⊢
    omega
  · rw [inter_eq_right.mpr, size,min_eq_right h]
    intro i hi
    simp [part] at hi ⊢
    omega
theorem bd {n : ℕ} (d : Fin n → ℕ) :
    (∑ i, (range (d i)).sum id) ≤ Nat.choose (∑ i, d i) 2 := by
  rw [Nat.choose_two_right,← sum_range_id]
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [sum_mul,sum_range_id_mul_two,sum_mul]
  apply sum_le_sum
  intro i hi
  simp only [id_eq,sum_range_id_mul_two]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (single_le_sum (f:=d) (by intros;omega) hi) _)
end H83Bridge
open H83Bridge

theorem Conjectures.Goldbach.Hpz83aBridge : (by
  classical
  exact
    ∀ (n : ℕ) (w x y : Fin n → ℕ), (∀ i, x i ≤ w i ∧ y i ≤ w i) →
      (∑ i, x i) = (∑ i, y i) →
      let m := ∑ i, (x i - y i)
      let L := fun A : Fin n → Finset ℕ => ∑ i, (A i).sum id
      ∃ A B : Fin n → Finset ℕ,
        (∀ i, A i ⊆ Finset.range (w i) ∧ B i ⊆ Finset.range (w i) ∧
          (A i).card = x i ∧ (B i).card = y i ∧ (A i ∩ B i).card = min (x i) (y i)) ∧
        Nat.dist (L A) (L B) ≤ Nat.choose m 2) := by
  classical
  intro n w x y hw eq m L
  refine ⟨fun i => part (x i) (y i), fun i => part (y i) (x i), ?_, ?_⟩
  · intro i
    have := hw i
    exact ⟨sdiff_subset.trans (range_mono (by omega)),sdiff_subset.trans (range_mono (by omega)),size _ _,size _ _,overlap _ _⟩
  have bal : (∑ i, (y i - x i)) = m := by
    have he : (∑ i, (y i - x i)) + (∑ i, x i) = m + (∑ i, y i) := by
      unfold m
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intros
      omega
    omega
  have aux (a b : Fin n → ℕ) :
      L (fun i => part (a i) (b i)) + (∑ i, (range (b i - a i)).sum id) =
        ∑ i, (range (max (a i) (b i))).sum id := by
    unfold L
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_sdiff (range_mono (by omega))
  have h := aux x y
  have g := aux y x
  have hh := h.trans ((sum_congr rfl (fun i _ => by rw [max_comm (x i) (y i)])).trans g.symm)
  have u := bd (fun i => y i - x i)
  have v := bd (fun i => x i - y i)
  rw [bal] at u
  change _ ≤ Nat.choose m 2 at v
  unfold Nat.dist
  omega
