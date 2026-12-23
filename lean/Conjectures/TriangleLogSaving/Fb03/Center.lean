import Conjectures.TriangleLogSaving.Fb03.CutBase

noncomputable section
namespace Rect
open Finset
open scoped Classical BigOperators

private theorem cut_cells (n : ℕ) : (cells n).Nonempty := by
  exact ⟨(P n, M n), mem_product.mpr
    ⟨mem_powerset.mpr (Subset.refl _), mem_powerset.mpr (Subset.refl _)⟩⟩

theorem norm_bound {n : ℕ} (f : ℕ × ℕ → ℝ) {S T : Finset ℕ} (hs : S ⊆ P n) (ht : T ⊆ M n) :
    |∑ x ∈ S ×ˢ T, f x| ≤ normCut n f := by
  have hst : (S,T) ∈ cells n := mem_product.mpr ⟨mem_powerset.mpr hs, mem_powerset.mpr ht⟩
  let value (z : Finset ℕ × Finset ℕ) := |∑ x ∈ z.1 ×ˢ z.2, f x|
  have he : normCut n f = (cells n).sup' ⟨(S,T), hst⟩ value :=
    dite_eq_left ⟨(S,T), hst⟩
  exact (le_sup' value hst).trans_eq he.symm

theorem norm_realize {n : ℕ} (f : ℕ × ℕ → ℝ) :
    ∃ S ⊆ P n, ∃ T ⊆ M n, normCut n f = |∑ x ∈ S ×ˢ T, f x| := by
  obtain ⟨z, hz, he⟩ := exists_mem_eq_sup' (cut_cells n) (fun z => |∑ x ∈ z.1 ×ˢ z.2, f x|)
  obtain ⟨hs, ht⟩ := mem_product.mp hz
  refine ⟨z.1, mem_powerset.mp hs, z.2, mem_powerset.mp ht, ?_⟩
  rw [normCut, dite_eq_left (cut_cells n)]
  exact he

private theorem cut_weight {A : Finset ℕ} {w : ℕ → ℝ} {b : ℝ} {g : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : ∀ S ⊆ A, |∑ i ∈ S, g i| ≤ b) :
    |∑ i ∈ A, w i * g i| ≤ b := by
  have upper (v : ℕ → ℝ) (h : ∀ S ⊆ A, ∑ i ∈ S, v i ≤ b) : ∑ i ∈ A, w i * v i ≤ b := by
    apply le_trans _ (h (A.filter fun i => 0 ≤ v i) (filter_subset _ _))
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact mul_le_of_le_one_left (by assumption) (hw i).2
    · exact mul_nonpos_of_nonneg_of_nonpos (hw i).1 (le_of_not_ge (by assumption))
  refine abs_le.mpr ⟨neg_le.mp ?_, upper g fun S hs => (abs_le.mp (hb S hs)).2⟩
  have hn : ∀ S ⊆ A, ∑ i ∈ S, -g i ≤ b := by
    intro S hs
    rw [sum_neg_distrib]
    exact neg_le.mpr (abs_le.mp (hb S hs)).1
  simpa only [mul_neg, sum_neg_distrib] using upper (fun i => -g i) hn

private theorem cut_two_weights {n : ℕ} (f : ℕ × ℕ → ℝ) {w v : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) :
    |∑ x ∈ rect n, w x.1 * v x.2 * f x| ≤ normCut n f := by
  rw [rect, sum_product]
  simp only [mul_assoc, ← mul_sum]
  apply cut_weight hw
  intro S hs
  rw [sum_comm]
  simp only [← mul_sum]
  apply cut_weight hv
  intro T ht
  rw [← sum_product_right S T f]
  exact norm_bound f hs ht

private theorem cut_flip {α β : Type} [DecidableEq β] (L : α → β)
    (D R : Finset α) (f : α → ℝ) :
    (∑ x ∈ D, (∑ y ∈ R.filter (fun y => L y = L x), f y) /
      (R.filter (fun y => L y = L x)).card) =
    ∑ y ∈ R, (((D.filter (fun x => L x = L y)).card:ℝ) /
      (R.filter (fun x => L x = L y)).card) * f y := by
  calc
    _ = ∑ x ∈ D, ∑ y ∈ R, if L x = L y then f y /
          (R.filter (fun z => L z = L y)).card else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_div, ← sum_filter]
      have he : (R.filter fun y => L x = L y) = (R.filter fun y => L y = L x) := by
        ext y
        simp only [mem_filter, eq_comm (a := L x)]
      rw [he]
      refine sum_congr rfl fun y hy => ?_
      simp only [(mem_filter.mp hy).2]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      ring

private def cut_block (d : ℕ) (A : Finset ℕ) (i : ℕ) :=
  A.filter fun x => x % d = i % d

private def cut_ratio (d : ℕ) (S A : Finset ℕ) (i : ℕ) : ℝ :=
  ((cut_block d S i).card:ℝ) / (cut_block d A i).card

private theorem cut_ratio_bounds (d : ℕ) {S A : Finset ℕ} (hs : S ⊆ A) (i : ℕ) :
    0 ≤ cut_ratio d S A i ∧ cut_ratio d S A i ≤ 1 := by
  have hi : cut_block d S i ⊆ cut_block d A i := filter_subset_filter _ hs
  unfold cut_ratio
  exact ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card hi)) (by positivity)⟩

private theorem cut_block_rect (d : ℕ) (S T : Finset ℕ) (x : ℕ × ℕ) :
    ((S ×ˢ T).filter fun y => y.1 % d = x.1 % d ∧ y.2 % d = x.2 % d) =
      cut_block d S x.1 ×ˢ cut_block d T x.2 := by
  ext y
  simp only [cut_block, mem_filter, mem_product]
  tauto

private theorem cut_avg (n : ℕ) (S T : Finset ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ x ∈ S ×ˢ T, avg n f x) = ∑ x ∈ rect n,
      cut_ratio (W n) S (P n) x.1 * cut_ratio (W n) T (M n) x.2 * f x := by
  have he := cut_flip (fun x : ℕ × ℕ => (x.1 % W n, x.2 % W n)) (S ×ˢ T) (rect n) f
  simp only [Prod.mk.injEq] at he
  unfold avg
  refine he.trans ?_
  refine sum_congr rfl fun x _ => ?_
  simp only [rect, cut_block_rect, card_product, Nat.cast_mul, cut_ratio, div_mul_div_comm]

theorem center_le (n : ℕ) (f : ℕ × ℕ → ℝ) :
    normCut n (avg n f) ≤ normCut n f := by
  obtain ⟨S, hs, T, ht, he⟩ := norm_realize (n := n) (avg n f)
  rw [he, cut_avg]
  exact cut_two_weights f (cut_ratio_bounds _ hs) (cut_ratio_bounds _ ht)

end Rect
end
