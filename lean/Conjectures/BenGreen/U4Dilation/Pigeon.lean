import Conjectures.BenGreen.U4Dilation.FiveBridge

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical BigOperators

variable {P : ℝ}

lemma fix_positions {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (R : X → Y → Prop) (H : Finset X) (hp : 0 < P) {a b : ℕ}
    (hH : (Fintype.card X : ℝ) ≤ P^a * H.card)
    (hR : ∀ x ∈ H, (Fintype.card Y : ℝ) ≤ P^b * (univ.filter (R x)).card) :
    ∃ (y : Y) (W : Finset X), W ⊆ H ∧
      (Fintype.card X : ℝ) ≤ P^(a+b) * W.card ∧ ∀ x ∈ W, R x y := by
  let A (y : Y) := H.filter fun x => R x y
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => (A y).card) univ_nonempty
  have hs := sum_le_sum hR
  have he : ∑ x ∈ H, ((univ.filter (R x)).card : ℝ) = ∑ z, ((A z).card : ℝ) := by
    simp only [A, ← sum_boole]
    rw [sum_comm]
  rw [sum_const, nsmul_eq_mul, ← mul_sum, he] at hs
  have hl := sum_le_sum (s := univ) fun z hz => Nat.cast_le (α := ℝ) |>.mpr (hy z hz)
  rw [sum_const, nsmul_eq_mul, card_univ] at hl
  refine ⟨y,A y,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card Y)
  calc
    _ ≤ P^a * H.card * (Fintype.card Y : ℝ) := mul_le_mul_of_nonneg_right hH (by positivity)
    _ = P^a * (H.card * (Fintype.card Y : ℝ)) := by ring
    _ ≤ P^a * (P^b * (Fintype.card Y * ((A y).card : ℝ))) :=
      mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
        (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma fix_models {X Y : Type} [Fintype X] [Nonempty X] [Nonempty Y]
    (R : X → Five Y → Prop) (W : Finset X) (hp : 0 < P) {a : ℕ}
    (hW : (Fintype.card X : ℝ) ≤ P^a * W.card)
    (J : Fin 5 → Finset Y) (hJ : ∀ i, ((J i).card : ℝ) ≤ P^54)
    (hR : ∀ x ∈ W, ∃ j : Five Y, (∀ i, j i ∈ J i) ∧ R x j) :
    ∃ (j : Five Y) (B : Finset X), (Fintype.card X : ℝ) ≤ P^(a+270) * B.card ∧
      ∀ x ∈ B, R x j := by
  choose! u hu hu' using hR
  obtain ⟨j,_,hj⟩ := pick_fibre W (dense_ne hW) u
  let B := W.filter fun x => u x = j
  have hi : W.image u ⊆ Fintype.piFinset J := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact Fintype.mem_piFinset.mpr (hu _ hx)
  have hcard : ((W.image u).card : ℝ) ≤ P^270 := by
    refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hJ i)).trans_eq (by
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul])
  refine ⟨j,B,?_,?_⟩
  · rw [pow_add, mul_assoc]
    have hcount : (W.card : ℝ) ≤ (W.image u).card * (B.card : ℝ) := by exact_mod_cast hj
    exact hW.trans (mul_le_mul_of_nonneg_left
      (hcount.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) (by positivity))
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [← he]
  exact hu' _ hx

end
end GreenDilation
