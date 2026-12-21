import Conjectures.TwinPrimes.OddtwinElementaryKernelTransport.Linear

namespace ElementaryKernelTransport

open Finset
open scoped Classical

private lemma split_term (T U V : Set ℝ)
    (hcover : ∀ t : ℝ, 0 ≤ t → (t ∈ T ↔ t ∈ U ∨ t ∈ V))
    (hdisj : ∀ t ∈ U, t ∉ V)
    (t z : ℝ) (ht : 0 ≤ t) :
    (if t ∈ T then z else 0) =
      (if t ∈ U then z else 0) + (if t ∈ V then z else 0) := by
  by_cases hu : t ∈ U
  · rw [ite_eq_left ((hcover t ht).mpr (Or.inl hu)), ite_eq_left hu,
      ite_eq_right (hdisj t hu), add_zero]
  · rw [ite_eq_right hu, zero_add]
    by_cases hv : t ∈ V
    · rw [ite_eq_left ((hcover t ht).mpr (Or.inr hv)), ite_eq_left hv]
    · have hnot : t ∉ T := fun h => ((hcover t ht).mp h).elim hu hv
      rw [ite_eq_right hnot, ite_eq_right hv]

private lemma split_Zc (c : ℝ) (n : ℕ) (T U V : Set ℝ)
    (hcover : ∀ t : ℝ, 0 ≤ t → (t ∈ T ↔ t ∈ U ∨ t ∈ V))
    (hdisj : ∀ t ∈ U, t ∉ V) :
    Zc n c T = fun m => Zc n c U m + Zc n c V m := by
  funext m
  unfold Zc Z
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  refine split_term T U V hcover hdisj _ _ ?_
  refine sum_nonneg fun x _ => ?_
  change 0 ≤ (x.1.1 : ℝ) / n
  positivity

private lemma split_A (c : ℝ) (n : ℕ) :
    Zc n c A = fun m => Zc n c L m + Zc n c B m := by
  refine split_Zc c n A L B ?_ ?_
  · intro t ht
    constructor
    · intro h
      rcases lt_or_ge t (6 / 25) with hl | hl
      · exact Or.inl ⟨ht, hl⟩
      · exact Or.inr ⟨hl, h⟩
    · rintro (h | h)
      · exact h.2.le.trans (by norm_num)
      · exact h.2
  · exact fun _ hl hb => hl.2.not_ge hb.1

private lemma split_B (c : ℝ) (n : ℕ) :
    Zc n c B = fun m => Zc n c H m + Zc n c I m := by
  refine split_Zc c n B H I ?_ ?_
  · intro t _
    constructor
    · intro h
      rcases lt_or_ge t (19 / 40) with hl | hl
      · exact Or.inr ⟨h.1, hl⟩
      · exact Or.inl ⟨hl, h.2⟩
    · rintro (h | h)
      · exact ⟨le_trans (by norm_num : (6 : ℝ) / 25 ≤ 19 / 40) h.1, h.2⟩
      · exact ⟨h.1, h.2.le.trans (by norm_num)⟩
  · exact fun _ hh hi => hi.2.not_ge hh.1

private lemma square_sum {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    D κ n s h (fun m => f m + g m) (fun m => f m + g m) =
      D κ n s h f f + 2 * D κ n s h g f + D κ n s h g g := by
  rw [D_add, D_symm κ n s h f (fun m => f m + g m), D_add,
    D_symm κ n s h g (fun m => f m + g m), D_add, D_symm κ n s h f g]
  ring

lemma bands {F : Type} [Field F] [Fintype F] (c κ : ℝ) (n : ℕ) (s : Fˣ)
    (h : Polynomial F) :
    let d := fun X Y => D κ n s h (Zc n c X) (Zc n c Y)
    d A A = d L L + 2 * d B L + d H H + 2 * d I H + d I I := by
  have hB : D κ n s h (Zc n c B) (Zc n c B) =
      D κ n s h (Zc n c H) (Zc n c H) + 2 * D κ n s h (Zc n c I) (Zc n c H) +
        D κ n s h (Zc n c I) (Zc n c I) := by
    rw [split_B, square_sum]
  dsimp only
  rw [split_A, square_sum, hB]
  ring

end ElementaryKernelTransport
